/-
The counting of the failures of the tests in the window argument: the wall strips are counted by the cost
average, and every other failure carries a weight of order `σ` in one of the two cost sums, within a window
of the site where it is seen.
-/
import FinalRotors.W1
import FinalRotors.R0
import FinalRotors.R12

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

namespace W1Sum

/-- Each of the three tested pairs is compatible. -/
theorem test_compatible (one : Bool) (ζ : ℂ) (a : Option (Fin 2)) :
    Compatible (testPair one ζ a).1 (testPair one ζ a).2 := by
  have h := prob_compatible one ζ
  cases a with
  | none => exact h
  | some j =>
    intro i
    have hi := h i
    cases one <;> simp only [testPair, Bool.false_eq_true, if_false, if_true] <;>
      rw [Function.update_apply] <;> split_ifs with hij
    all_goals first
      | exact hi
      | (subst hij; omega)

/-- Over a window the phase moves by at most `σ / 4`. -/
theorem phase_close {q m : Z2} (T : TorusFields q m) (lam θ : ℂ) {σ K : ℝ} (hσ : 0 ≤ σ) (hK : 1 ≤ K)
    (hσK : σ ≤ 1 / (6 * K)) (hq : 0 < ‖toC q‖) (heps : epsOf lam q m ≤ 2 * σ ^ 3) {x y : Z2}
    (hy : y ∈ win K q x) : ‖zetaAt T lam θ y - zetaAt T lam θ x‖ ≤ σ / 4 := by
  have hsub : zetaAt T lam θ y - zetaAt T lam θ x
      = mu lam q m * (starRingEnd ℂ) ((toC y - toC x) / toC q) := by
    simp only [zetaAt, Mmap, map_div₀, map_sub]
    ring
  have hd : ‖toC y - toC x‖ ≤ 2 * (K * ‖toC q‖) := by
    have hre : (toC y - toC x).re = (y 0 : ℝ) - x 0 := by simp [toC]
    have him : (toC y - toC x).im = (y 1 : ℝ) - x 1 := by simp [toC]
    have h := Complex.norm_le_abs_re_add_abs_im (toC y - toC x)
    rw [hre, him] at h
    linarith [hy 0, hy 1]
  have hdiv : ‖(starRingEnd ℂ) ((toC y - toC x) / toC q)‖ ≤ 2 * K := by
    rw [RCLike.norm_conj, norm_div, div_le_iff₀ hq]
    linarith
  rw [hsub, norm_mul]
  have h1 : ‖mu lam q m‖ ≤ 2 * σ ^ 3 := heps
  have h2 : σ * (6 * K) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hσK
  have h3 : σ ≤ 1 := by nlinarith
  have h4 : σ ^ 2 * (16 * K) ≤ 1 := by
    have h5 : (σ * (6 * K)) * (σ * (6 * K)) ≤ 1 := mul_le_one₀ h2 (by positivity) h2
    have h6 : σ ^ 2 * (16 * K) ≤ σ ^ 2 * (36 * K ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg σ)
    nlinarith
  calc ‖mu lam q m‖ * ‖(starRingEnd ℂ) ((toC y - toC x) / toC q)‖
      ≤ 2 * σ ^ 3 * (2 * K) := mul_le_mul h1 hdiv (norm_nonneg _) (by positivity)
    _ = σ / 4 * (σ ^ 2 * (16 * K)) := by ring
    _ ≤ σ / 4 := mul_le_of_le_one_right (by positivity) h4

/-- The number of sites off the wall strips that see a failure of one loss, against the sum of that loss. -/
theorem bad_le (hcover : w1_cover) {q m : Z2} (T : TorusFields q m) (one : Bool) (lam θ : ℂ)
    {cw Cst σ K S : ℝ} (hcw : 0 < cw) (hσ : 0 < σ) (hK : 1 ≤ K) (hσK : σ ≤ 1 / (6 * K)) (hq : 5 ≤ ‖toC q‖)
    (heps : epsOf lam q m ≤ 2 * σ ^ 3) (hS : 2 * K * ‖toC q‖ + 2 ≤ S)
    (hw : ∀ ζ ζ' : ℂ, ¬ NearWall σ ζ → ‖ζ' - ζ‖ ≤ σ / 4 → ∀ a : Option (Fin 2),
      cw * σ ≤ wt_a Cst σ .sharp one ζ' (testPair one ζ a).1 (testPair one ζ a).2)
    (c : ℂ) (loss : ℂ → Z2 → Z2 → Z2 → ℝ)
    (hhalf : ∀ y, y ∈ boxAt c (2 * S) → (∀ d, y + step d ∈ boxAt c (2 * S)) → ∀ k ℓ : Z2, Compatible k ℓ →
      loss (zetaAt T lam θ y) y k ℓ ≠ 0 → 1 / 2 ≤ loss (zetaAt T lam θ y) y k ℓ)
    (Bad : Set Z2) (hbox : ∀ x ∈ Bad, x ∈ boxAt c S)
    (hbad : ∀ x ∈ Bad, ¬ NearWall σ (zetaAt T lam θ x) ∧ ∃ a : Option (Fin 2), ∃ y ∈ win K q x,
      loss (zetaAt T lam θ y) y (testPair one (zetaAt T lam θ x) a).1
        (testPair one (zetaAt T lam θ x) a).2 ≠ 0) :
    (Bad.ncard : ℝ≥0∞) ≤ ENNReal.ofReal (18 * K ^ 2 * ‖toC q‖ ^ 2 / (cw * σ))
      * DsumOf T Cst σ .sharp one lam θ loss (boxAt c (2 * S)) := by
  set g : Z2 → ℝ≥0∞ := fun y => ∑' a : Z2 × Z2, ENNReal.ofReal
    (wt_a Cst σ .sharp one (zetaAt T lam θ y) a.1 a.2 * loss (zetaAt T lam θ y) y a.1 a.2) with hg
  have hD : DsumOf T Cst σ .sharp one lam θ loss (boxAt c (2 * S))
      = ∑' y : boxAt c (2 * S), g y := rfl
  have hq0 : 0 < ‖toC q‖ := by linarith
  have hKq : 5 ≤ K * ‖toC q‖ := by nlinarith
  have hcs : 0 < cw * σ := mul_pos hcw hσ
  have hfail : ∀ x ∈ Bad, ∃ y ∈ boxAt c (2 * S), (∀ i, |(y i : ℝ) - x i| ≤ K * ‖toC q‖) ∧
      1 ≤ ENNReal.ofReal (2 / (cw * σ)) * g y := by
    intro x hx
    obtain ⟨hwall, a, y, hy, hne⟩ := hbad x hx
    have hxS := hbox x hx
    have hyB : y ∈ boxAt c (2 * S) := W1.near_box hxS hy (by linarith)
    have hyd : ∀ d, y + step d ∈ boxAt c (2 * S) := by
      intro d
      refine W1.near_box (t := K * ‖toC q‖ + 1) hxS (fun i => ?_) (by linarith)
      have e : (((y + step d) i : ℤ) : ℝ) - x i = ((y i : ℝ) - x i) + (step d i : ℝ) := by
        rw [Pi.add_apply]
        push_cast
        ring
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add (hy i) (W1.step_coord d i))
    refine ⟨y, hyB, hy, ?_⟩
    set p := testPair one (zetaAt T lam θ x) a with hp
    have hl := hhalf y hyB hyd p.1 p.2 (test_compatible one _ a) hne
    have hwt := hw _ _ hwall (phase_close T lam θ hσ.le hK hσK hq0 heps hy) a
    have hterm : ENNReal.ofReal (cw * σ / 2) ≤ g y := by
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.le_tsum p)
      calc cw * σ / 2 = cw * σ * (1 / 2) := by ring
        _ ≤ _ := mul_le_mul hwt hl (by norm_num) (hcs.le.trans hwt)
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (2 / (cw * σ)) * ENNReal.ofReal (cw * σ / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
          congr 1
          field_simp
      _ ≤ _ := mul_le_mul_right hterm _
  have h := hcover (boxAt c (2 * S)) Bad (K * ‖toC q‖) (fun y => ENNReal.ofReal (2 / (cw * σ)) * g y)
    (by linarith) hfail
  rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)] at h
  rw [hD]
  refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have h9 : (2 * (K * ‖toC q‖) + 1) ^ 2 ≤ 9 * (K ^ 2 * ‖toC q‖ ^ 2) := by
    have := pow_le_pow_left₀ (by linarith) (show 2 * (K * ‖toC q‖) + 1 ≤ 3 * (K * ‖toC q‖) by linarith) 2
    calc _ ≤ (3 * (K * ‖toC q‖)) ^ 2 := this
      _ = 9 * (K ^ 2 * ‖toC q‖ ^ 2) := by ring
  calc (2 * (K * ‖toC q‖) + 1) ^ 2 * (2 / (cw * σ))
      ≤ 9 * (K ^ 2 * ‖toC q‖ ^ 2) * (2 / (cw * σ)) := mul_le_mul_of_nonneg_right h9 (by positivity)
    _ = 18 * K ^ 2 * ‖toC q‖ ^ 2 / (cw * σ) := by ring

/-- A nonzero ordinary loss inside the square is at least one half. -/
theorem lossF_half (hpay : edgeFacts) {q m : Z2} (hq : q ≠ 0) (T : TorusFields q m) {B : Set Z2}
    {lam θ : ℂ} {X : Sys} (hX : IsSystem B lam θ X) (y : Z2) (hy : y ∈ B) (hyd : ∀ d, y + step d ∈ B)
    (k ℓ : Z2) (hc : Compatible k ℓ) (hne : lossF T X lam (zetaAt T lam θ y) y k ℓ ≠ 0) :
    1 / 2 ≤ lossF T X lam (zetaAt T lam θ y) y k ℓ := by
  have hn : ∀ d, ∃ n : ℕ, edgeLoss T X lam (zetaAt T lam θ y) y k ℓ d = n := fun d =>
    (hpay q m hq T B lam θ X hX y d hy (hyd d) k ℓ hc).1
  choose n hn using hn
  have e : lossF T X lam (zetaAt T lam θ y) y k ℓ = ((∑ d, n d : ℕ) : ℝ) / 2 := by
    rw [W1.lossF_edges, Nat.cast_sum]
    exact congrArg (· / 2) (Finset.sum_congr rfl fun d _ => hn d)
  rw [e] at hne ⊢
  have h1 : (∑ d, n d) ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, zero_div] at hne
    exact hne rfl
  have h2 : (1 : ℝ) ≤ ((∑ d, n d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h1
  linarith

/-- A nonzero stack loss inside the square is at least one half. -/
theorem lossS_half (hstack : stackFacts) {q m : Z2} (hq : q ≠ 0) (T : TorusFields q m) (R : RotorFields T)
    {B : Set Z2} {lam θ : ℂ} {X : Sys} (hX : IsSystem B lam θ X) (y : Z2) (hy : y ∈ B)
    (hyd : ∀ d, y + step d ∈ B) (k ℓ : Z2) (hc : Compatible k ℓ)
    (hne : lossS T R X lam (zetaAt T lam θ y) y k ℓ ≠ 0) :
    1 / 2 ≤ lossS T R X lam (zetaAt T lam θ y) y k ℓ := by
  obtain ⟨_, _, h⟩ := hstack
  obtain ⟨n, hn⟩ := (h q m hq T R B lam θ X hX y hy hyd k ℓ hc).1
  rw [hn] at hne ⊢
  have h1 : n ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hne
    exact hne rfl
  have h2 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h1
  linarith

/-- From the bound for one loss to the form of the final sum. -/
theorem into_final {n : ℕ} {a C σ Q : ℝ} {D A : ℝ≥0∞} (h : (n : ℝ≥0∞) ≤ ENNReal.ofReal a * D)
    (ha : a ≤ C / σ * Q) (hC : 0 ≤ C / σ) (hDA : D ≤ A) :
    (n : ℝ≥0∞) ≤ ENNReal.ofReal (C / σ) * (ENNReal.ofReal Q * A) := by
  rw [← mul_assoc, ← ENNReal.ofReal_mul hC]
  exact h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ha) hDA)

end W1Sum

/-- The counting of the failures. -/
theorem w1_sum_holds : w1_sum := by
  intro hcost hweight hcover hpay hstack c0 Cu Cst K hc0 hCst hK
  obtain ⟨Kc, σ₁, hσ₁, hL⟩ := hcost c0 Cu Cst hc0 hCst
  obtain ⟨cw, σw, hcw, hσw, hw⟩ := hweight
  set C : ℝ := 8 * |Kc| + 18 * K ^ 2 / cw with hCdef
  have hK0' : 0 < K := by linarith
  refine ⟨C, min (min σ₁ σw) (min (1 / (6 * K)) (1 / (2 * (1 + Cst)))),
    lt_min (lt_min hσ₁ hσw) (lt_min (by positivity) (by positivity)), ?_⟩
  intro σ hσ hσle K0 hK0 Cs
  have hσ1 : σ ≤ σ₁ := hσle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσ2 : σ ≤ σw := hσle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσK : σ ≤ 1 / (6 * K) := hσle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσC : σ ≤ 1 / (2 * (1 + Cst)) := hσle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCσ : Cst * σ ^ 2 ≤ 1 / 2 := by
    have h1 : σ * (2 * (1 + Cst)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hσC
    have h2 : σ ≤ 1 := by nlinarith
    have h3 : Cst * σ ^ 2 ≤ Cst * σ := by
      refine mul_le_mul_of_nonneg_left ?_ hCst
      rw [sq]
      exact mul_le_of_le_one_left hσ.le h2
    nlinarith
  obtain ⟨Q₀, hQ⟩ := hL σ hσ hσ1
  set M : ℝ := 2 * K + 2 + σ ^ (-(6 : ℝ)) with hM
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.1 (((W1.le_S0 M).and
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).eventually_ge_atTop Q₀)).and
    (Filter.eventually_ge_atTop (1 : ℝ)))
  refine ⟨r₀, fun r hr lam θ q₁ m₁ q₂ m₂ hgood c T₁ R₁ T₂ R₂ hU1 hU2 X X' hX hX' => ?_⟩
  obtain ⟨⟨hSM, hQr⟩, hr1⟩ := hr₀ r hr
  obtain ⟨hA1, hA2, hq2low, hq1up, hKq, -⟩ := hgood
  have hq2le : ‖toC q₂‖ ≤ ‖toC q₁‖ :=
    (le_mul_of_one_le_left (norm_nonneg _) hK0).trans hKq
  set a : ℝ := r ^ ((1 : ℝ) / 500) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow hr1 (by norm_num)
  have hs6 : 0 ≤ σ ^ (-(6 : ℝ)) := Real.rpow_nonneg hσ.le _
  have hM2 : 2 * K + 2 ≤ M := by linarith
  have hMS : M * a + M ≤ S0 r := hSM
  have hMa : 0 ≤ M * a := mul_nonneg (by linarith) (by linarith)
  have hS1 : 1 ≤ S0 r := by linarith
  -- both periods are small against the square
  have hsmall : ∀ Q : ℝ, 0 ≤ Q → Q ≤ a →
      2 * K * Q + 2 ≤ S0 r ∧ σ ^ (-(6 : ℝ)) * Q ≤ S0 r ∧ Q ≤ S0 r := by
    intro Q hQ0 hQa
    have h1 : 2 * K * Q ≤ 2 * K * a := mul_le_mul_of_nonneg_left hQa (by positivity)
    have h2 : 2 * K * a ≤ M * a := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h3 : σ ^ (-(6 : ℝ)) * Q ≤ M * a := mul_le_mul (by linarith) hQa hQ0 (by linarith)
    have h4 : 1 * a ≤ M * a := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨hS1a, hS1b, hS1c⟩ := hsmall _ (norm_nonneg (toC q₁)) hq1up
  obtain ⟨hS2a, hS2b, hS2c⟩ := hsmall _ (norm_nonneg (toC q₂)) (hq2le.trans hq1up)
  have hQ2 : Q₀ ≤ ‖toC q₂‖ := hQr.trans hq2low
  have hQ1 : Q₀ ≤ ‖toC q₁‖ := hQ2.trans hq2le
  have hne : ∀ q : Z2, 5 ≤ ‖toC q‖ → q ≠ 0 := by
    rintro q h rfl
    have h0 : toC (0 : Z2) = 0 := by apply Complex.ext <;> simp [toC]
    rw [h0, norm_zero] at h
    norm_num at h
  -- the wall strips
  have hbox4 : ((boxAt c (S0 r)).ncard : ℝ) ≤ 4 * S0 r ^ 2 := by
    refine (R1.ncard_boxAt_le c (by linarith)).trans ?_
    have h := pow_le_pow_left₀ (by linarith) (show S0 r + 1 ≤ 2 * S0 r by linarith) 2
    calc _ ≤ (2 * S0 r) ^ 2 := h
      _ = 4 * S0 r ^ 2 := by ring
  have hwallbound : ∀ n : ℕ, (n : ℝ) ≤ Kc * σ * (boxAt c (S0 r)).ncard → (n : ℝ) ≤ 4 * |Kc| * σ * S0 r ^ 2 := by
    intro n hn
    refine hn.trans ?_
    calc Kc * σ * (boxAt c (S0 r)).ncard ≤ |Kc| * σ * (4 * S0 r ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hσ.le) hbox4 (Nat.cast_nonneg _)
            (mul_nonneg (abs_nonneg _) hσ.le)
      _ = 4 * |Kc| * σ * S0 r ^ 2 := by ring
  set W₁ : Set Z2 := {x | x ∈ boxAt c (S0 r) ∧ NearWall σ (zetaAt T₁ lam θ x)} with hW₁
  set W₂ : Set Z2 := {x | x ∈ boxAt c (S0 r) ∧ NearWall σ (zetaAt T₂ lam θ x)} with hW₂
  have hn1 : (W₁.ncard : ℝ) ≤ 4 * |Kc| * σ * S0 r ^ 2 :=
    hwallbound _ ((hQ true lam q₁ m₁ hA1 hQ1 T₁ R₁ hU1 θ c (S0 r) hS1c).2.2.2 hS1b)
  have hn2 : (W₂.ncard : ℝ) ≤ 4 * |Kc| * σ * S0 r ^ 2 :=
    hwallbound _ ((hQ false lam q₂ m₂ hA2 hQ2 T₂ R₂ hU2 θ c (S0 r) hS2c).2.2.2 hS2b)
  -- the failures
  set BF : Sys → Set Z2 := fun Y => {x | x ∈ boxAt c (S0 r) ∧ ¬ NearWall σ (zetaAt T₁ lam θ x) ∧
    ∃ b : Option (Fin 2), ∃ y ∈ win K q₁ x, lossF T₁ Y lam (zetaAt T₁ lam θ y) y
      (testPair true (zetaAt T₁ lam θ x) b).1 (testPair true (zetaAt T₁ lam θ x) b).2 ≠ 0} with hBF
  set BS : Sys → Set Z2 := fun Y => {x | x ∈ boxAt c (S0 r) ∧ ¬ NearWall σ (zetaAt T₂ lam θ x) ∧
    ∃ b : Option (Fin 2), ∃ y ∈ win K q₂ x, lossS T₂ R₂ Y lam (zetaAt T₂ lam θ y) y
      (testPair false (zetaAt T₂ lam θ x) b).1 (testPair false (zetaAt T₂ lam θ x) b).2 ≠ 0} with hBS
  have hCle : 18 * K ^ 2 / cw ≤ C := by
    have := abs_nonneg Kc
    linarith
  have hC0 : 0 ≤ C := le_trans (by positivity) hCle
  have hcoef : ∀ Q : ℝ, 18 * K ^ 2 * Q ^ 2 / (cw * σ) ≤ C / σ * Q ^ 2 := by
    intro Q
    have e : 18 * K ^ 2 * Q ^ 2 / (cw * σ) = 18 * K ^ 2 / cw / σ * Q ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCle hσ.le) (sq_nonneg _)
  have hFb : ∀ Y : Sys, IsSystem (boxAt c (2 * S0 r)) lam θ Y →
      ((BF Y).ncard : ℝ≥0∞) ≤ ENNReal.ofReal (C / σ) * (ENNReal.ofReal (‖toC q₁‖ ^ 2) *
        Asum T₁ R₁ Y Cst σ true lam θ (boxAt c (2 * S0 r))) := by
    intro Y hY
    refine W1Sum.into_final (W1Sum.bad_le hcover T₁ true lam θ hcw hσ hK hσK hA1.1 hA1.2.2.2.1 hS1a
      (fun ζ ζ' => hw Cst σ hCst hσ hσ2 hCσ true ζ ζ') c _
      (fun y hy hyd k ℓ hc h => W1Sum.lossF_half hpay (hne q₁ hA1.1) T₁ hY y hy hyd k ℓ hc h)
      (BF Y) (fun x hx => hx.1) (fun x hx => hx.2)) (hcoef _) (div_nonneg hC0 hσ.le) ?_
    exact le_self_add
  have hSb : ∀ Y : Sys, IsSystem (boxAt c (2 * S0 r)) lam θ Y →
      ((BS Y).ncard : ℝ≥0∞) ≤ ENNReal.ofReal (C / σ) * (ENNReal.ofReal (‖toC q₂‖ ^ 2) *
        Asum T₂ R₂ Y Cst σ false lam θ (boxAt c (2 * S0 r))) := by
    intro Y hY
    refine W1Sum.into_final (W1Sum.bad_le hcover T₂ false lam θ hcw hσ hK hσK hA2.1 hA2.2.2.2.1 hS2a
      (fun ζ ζ' => hw Cst σ hCst hσ hσ2 hCσ false ζ ζ') c _
      (fun y hy hyd k ℓ hc h => W1Sum.lossS_half hstack (hne q₂ hA2.1) T₂ R₂ hY y hy hyd k ℓ hc h)
      (BS Y) (fun x hx => hx.1) (fun x hx => hx.2)) (hcoef _) (div_nonneg hC0 hσ.le) ?_
    exact le_add_self
  have hcover' : failSet T₁ T₂ R₂ X X' lam θ σ K (boxAt c (S0 r))
      ⊆ (W₁ ∪ W₂) ∪ ((BF X ∪ BF X') ∪ (BS X ∪ BS X')) := by
    rintro x ⟨hx, hfail⟩
    by_cases h1 : NearWall σ (zetaAt T₁ lam θ x)
    · exact Or.inl (Or.inl ⟨hx, h1⟩)
    by_cases h2 : NearWall σ (zetaAt T₂ lam θ x)
    · exact Or.inl (Or.inr ⟨hx, h2⟩)
    rcases hfail with h | h | ⟨Y, hY, b, h | h⟩
    · exact absurd h h1
    · exact absurd h h2
    · have hm : x ∈ BF Y := ⟨hx, h1, b, h⟩
      rcases hY with rfl | rfl
      · exact Or.inr (Or.inl (Or.inl hm))
      · exact Or.inr (Or.inl (Or.inr hm))
    · have hm : x ∈ BS Y := ⟨hx, h2, b, h⟩
      rcases hY with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl hm))
      · exact Or.inr (Or.inr (Or.inr hm))
  have hfin : ((W₁ ∪ W₂) ∪ ((BF X ∪ BF X') ∪ (BS X ∪ BS X'))).Finite := by
    refine (boxAt_finite c (S0 r)).subset ?_
    rintro x ((h | h) | ((h | h) | (h | h))) <;> exact h.1
  have hcard : (failSet T₁ T₂ R₂ X X' lam θ σ K (boxAt c (S0 r))).ncard
      ≤ (W₁.ncard + W₂.ncard)
        + (((BF X).ncard + (BF X').ncard) + ((BS X).ncard + (BS X').ncard)) := by
    refine (Set.ncard_le_ncard hcover' hfin).trans ((Set.ncard_union_le _ _).trans (add_le_add
      (Set.ncard_union_le _ _) ((Set.ncard_union_le _ _).trans (add_le_add
        (Set.ncard_union_le _ _) (Set.ncard_union_le _ _)))))
  have hwalls : ((W₁.ncard + W₂.ncard : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (C * σ * S0 r ^ 2) := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have h8 : 8 * |Kc| ≤ C := by
      have : 0 ≤ 18 * K ^ 2 / cw := by positivity
      linarith
    have h9 : 8 * |Kc| * σ * S0 r ^ 2 ≤ C * σ * S0 r ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 hσ.le) (sq_nonneg _)
    push_cast
    linarith
  rw [ENNReal.ofReal_natCast]
  refine (Nat.cast_le.2 hcard).trans ?_
  rw [Nat.cast_add]
  refine add_le_add hwalls ?_
  simp only [mul_add]
  push_cast
  exact add_le_add (add_le_add (hFb X hX) (hFb X' hX')) (add_le_add (hSb X hX) (hSb X' hX'))

end FinalRotors

#print axioms FinalRotors.w1_sum_holds
