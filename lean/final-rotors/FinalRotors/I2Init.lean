/-
Symmetry in final rotors: the initial bound on the first square from the orthogonality estimate and the bound
for one system. `σ` is chosen first, then the radius: the square has side about `r^{1/20}` and the periods are
between `r^{1/1000}` and `r^{1/500}`.
-/
import FinalRotors.I2
import FinalRotors.Sc

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex Filter
open scoped ENNReal

theorem i2_init_holds : i2_init := by
  intro ho habs htr heta hmono hsys c0 Cu hc0
  obtain ⟨Ct, hCt⟩ := htr c0 Cu hc0
  obtain ⟨Cst1, ha⟩ := habs c0 Cu Ct hc0
  refine ⟨max Cst1 0, fun Cst Cs hCst => ?_⟩
  have hCst0 : 0 ≤ Cst := le_trans (le_max_right _ _) hCst
  obtain ⟨K, M, σ1, hσ1, H1⟩ := ha Cst (le_trans (le_max_left _ _) hCst) hCst0
  obtain ⟨σ2, hσ2, H2⟩ := hCt Cst hCst0
  obtain ⟨Ko, ro, hO⟩ := ho Cs Ct
  refine ⟨max K 0, min σ1 σ2, lt_min hσ1 hσ2, fun σ hσ hσle K0 hK0 => ?_⟩
  obtain ⟨Q1, G1⟩ := H1 σ hσ (hσle.trans (min_le_left _ _))
  obtain ⟨Q2, G2⟩ := H2 σ hσ (hσle.trans (min_le_right _ _))
  set Mb : ℝ := max M (σ ^ (-(6 : ℝ))) with hMb
  set Kp : ℝ := max Ko 0 with hKp
  have hKp0 : 0 ≤ Kp := le_max_right _ _
  have big : ∀ (a b : ℝ), 0 < a → ∀ᶠ r : ℝ in atTop, b ≤ r ^ a := fun a b ha =>
    (tendsto_rpow_atTop ha).eventually_ge_atTop b
  have hev : ∀ᶠ r : ℝ in atTop, 1 ≤ r ∧ ro ≤ r ∧ max Q1 Q2 ≤ r ^ ((1 : ℝ) / 1000) ∧
      2 * Mb ≤ r ^ ((24 : ℝ) / 500) ∧ 2 * Kp / σ ^ 2 ≤ r ^ ((9 : ℝ) / 4000) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ro,
      big (1 / 1000) (max Q1 Q2) (by norm_num), big (24 / 500) (2 * Mb) (by norm_num),
      big (9 / 4000) (2 * Kp / σ ^ 2) (by norm_num)] with r h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 hev
  refine ⟨r₀, fun n A u hA r hr hrr z hann hReg q₁ m₁ q₂ m₂ hGP => ?_⟩
  obtain ⟨hr1, hro, hQ, hMr, hKr⟩ := hr₀ r hrr
  have hr0 : 0 < r := by linarith
  obtain ⟨hap1, hap2, hq2lo, hq1hi, hK, hShift⟩ := hGP
  obtain ⟨hS1, _, hS2⟩ := S0_bounds hr1
  have hSpos : 0 < S0 r := by linarith
  have hq21 : ‖toC q₂‖ ≤ ‖toC q₁‖ := le_trans (le_mul_of_one_le_left (norm_nonneg _) hK0) hK
  have hq2hi : ‖toC q₂‖ ≤ r ^ ((1 : ℝ) / 500) := hq21.trans hq1hi
  have hq1lo : r ^ ((1 : ℝ) / 1000) ≤ ‖toC q₁‖ := hq2lo.trans hq21
  have hz : z ≠ 0 := by
    have h : 0 < cutInv r := Real.rpow_pos_of_pos hr0 _
    exact norm_pos_iff.1 (h.trans_le hann.1)
  have hbig : (1 : ℝ) ≤ 20 * S0 r ^ 2 := by nlinarith
  obtain ⟨η, hη⟩ := heta _ _ _ hbig hReg.2.1
  obtain ⟨η', hη'⟩ := heta _ _ _ hbig hReg.2.2
  obtain ⟨m0, _, hT⟩ := hO n A u hA r hr hro z hann hReg hShift η η' hη hη'
  have hside : boxAt (r * z) (10 * S0 r) ⊆ boxAt (r * z) (20 * S0 r ^ 2) :=
    boxAt_mono _ (by nlinarith)
  have hX : ∀ (w : (Fin 2 → ℤ) → ℕ), w = u ∨ w = rotCount A u → ∀ η : Fin 2 → AlignedRotor.Z2 → ℝ,
      IsEta (fun x => (w x : ℤ)) (boxAt (r * z) (20 * S0 r ^ 2)) η →
      IsSystem (boxAt (r * z) (10 * S0 r)) (lamOf z) (theta0 r z - m0) (trueSys (fun x => (w x : ℤ)) r z m0 η) :=
    fun w hw η h => hmono _ _ _ _ _ hside (hsys n A u hA r z m0 hz _ hReg w hw η h)
  -- one period
  have period : ∀ (one : Bool) (q m : AlignedRotor.Z2), Approx one σ c0 (lamOf z) q m →
      r ^ ((1 : ℝ) / 1000) ≤ ‖toC q‖ → ‖toC q‖ ≤ r ^ ((1 : ℝ) / 500) →
      ∀ (T : TorusFields q m) (R : RotorFields T), UniformRefs Cu T R →
        Asum T R (trueSys (fun x => (u x : ℤ)) r z m0 η) Cst σ one (lamOf z) (theta0 r z - m0)
            (boxAt (r * z) (4 * S0 r)) ≤ ENNReal.ofReal (max K 0 * σ ^ 2 * S0 r ^ 2 / ‖toC q‖ ^ 2) ∧
        Asum T R (trueSys (fun x => (rotCount A u x : ℤ)) r z m0 η') Cst σ one (lamOf z) (theta0 r z - m0)
            (boxAt (r * z) (4 * S0 r)) ≤ ENNReal.ofReal (max K 0 * σ ^ 2 * S0 r ^ 2 / ‖toC q‖ ^ 2) := by
    intro one q m happ hlo hhi T R hU
    have hqpos : 0 < ‖toC q‖ := lt_of_lt_of_le (by norm_num) happ.1
    have hN : NN q = ‖toC q‖ ^ 2 := by rw [NN, Complex.normSq_eq_norm_sq]
    have g1 := G1 one (lamOf z) q m happ ((le_max_left _ _).trans (hQ.trans hlo)) T R hU
    have g2 := G2 one (lamOf z) q m happ ((le_max_right _ _).trans (hQ.trans hlo)) T R hU
    -- the square is much larger than the period
    have hMq : Mb * ‖toC q‖ ≤ S0 r := by
      have h0 : 0 ≤ r ^ ((24 : ℝ) / 500) / 2 := by positivity
      have h1 : Mb * ‖toC q‖ ≤ r ^ ((24 : ℝ) / 500) / 2 * r ^ ((1 : ℝ) / 500) :=
        mul_le_mul (by linarith) hhi hqpos.le h0
      have h2 : r ^ ((24 : ℝ) / 500) / 2 * r ^ ((1 : ℝ) / 500) = r ^ ((1 : ℝ) / 20) / 2 := by
        rw [div_mul_eq_mul_div, ← Real.rpow_add hr0]
        norm_num
      linarith
    have hMS : M * ‖toC q‖ ≤ S0 r := le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hqpos.le) hMq
    have h6S : σ ^ (-(6 : ℝ)) * ‖toC q‖ ≤ S0 r :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hqpos.le) hMq
    -- the trial sums
    have hsmall : Ko * S0 r ^ (-((1 : ℝ) / 8)) * S0 r ^ 2 ≤ σ ^ 2 * S0 r ^ 2 / NN q := by
      have hN0 : 0 < NN q := by rw [hN]; positivity
      have hS8 : S0 r ^ (-((1 : ℝ) / 8)) ≤ 2 * r ^ (-((1 : ℝ) / 160)) := by
        have h1 : r ^ ((1 : ℝ) / 20) / 2 ≤ S0 r := by linarith
        have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (show -((1 : ℝ) / 8) ≤ 0 by norm_num)
        have h3 : (r ^ ((1 : ℝ) / 20) / 2) ^ (-((1 : ℝ) / 8))
            = r ^ (-((1 : ℝ) / 160)) * (2 : ℝ) ^ ((1 : ℝ) / 8) := by
          rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hr0.le,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
          norm_num
        have h4 : (2 : ℝ) ^ ((1 : ℝ) / 8) ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (show (1 : ℝ) / 8 ≤ 1 by norm_num)
        rw [h3] at h2
        refine h2.trans ?_
        rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
      have hNr : NN q ≤ r ^ ((1 : ℝ) / 250) := by
        rw [hN]
        refine (pow_le_pow_left₀ hqpos.le hhi 2).trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
        norm_num
      have key : Ko * S0 r ^ (-((1 : ℝ) / 8)) * NN q ≤ σ ^ 2 := by
        have h1 : Ko * S0 r ^ (-((1 : ℝ) / 8)) * NN q
            ≤ Kp * (2 * r ^ (-((1 : ℝ) / 160))) * r ^ ((1 : ℝ) / 250) :=
          mul_le_mul (mul_le_mul (le_max_left _ _) hS8 (Real.rpow_nonneg hSpos.le _) hKp0) hNr hN0.le
            (mul_nonneg hKp0 (by positivity))
        have h2 : Kp * (2 * r ^ (-((1 : ℝ) / 160))) * r ^ ((1 : ℝ) / 250)
            = 2 * Kp * (r ^ ((9 : ℝ) / 4000))⁻¹ := by
          rw [← Real.rpow_neg hr0.le, show -((9 : ℝ) / 4000) = -((1 : ℝ) / 160) + 1 / 250 by norm_num,
            Real.rpow_add hr0]
          ring
        have h3 : 2 * Kp * (r ^ ((9 : ℝ) / 4000))⁻¹ ≤ σ ^ 2 := by
          have hp : 0 < r ^ ((9 : ℝ) / 4000) := by positivity
          rw [← div_eq_mul_inv, div_le_iff₀ hp]
          rw [div_le_iff₀ (by positivity)] at hKr
          linarith
        linarith
      rw [le_div_iff₀ hN0]
      have := mul_le_mul_of_nonneg_right key (sq_nonneg (S0 r))
      linarith
    have trials : ∀ s : Scale, Nonempty (TrialFields T R Cst σ Ct s one (lamOf z) (theta0 r z - m0)) :=
      fun s => g2 s _
    have concl : ∀ X : Sys, IsSystem (boxAt (r * z) (10 * S0 r)) (lamOf z) (theta0 r z - m0) X →
        (∀ (s : Scale) (F : TrialFields T R Cst σ Ct s one (lamOf z) (theta0 r z - m0)), ∀ j ∈ ({4, 8} : Finset ℕ),
          ∀ Ω : Finset AlignedRotor.Z2, (Ω : Set AlignedRotor.Z2) = boxAt (r * z) (j * S0 r) →
            |F.TsumF X Ω| + |F.TsumS X Ω| ≤ σ ^ 2 * S0 r ^ 2 / NN q) →
        Asum T R X Cst σ one (lamOf z) (theta0 r z - m0) (boxAt (r * z) (4 * S0 r))
          ≤ ENNReal.ofReal (max K 0 * σ ^ 2 * S0 r ^ 2 / ‖toC q‖ ^ 2) := by
      intro X hXs htrial
      refine (g1 (theta0 r z - m0) (r * z) (S0 r) hMS h6S trials X hXs htrial).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [hN]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg σ))
        (sq_nonneg (S0 r))
    refine ⟨concl _ (hX u (Or.inl rfl) η hη) ?_, concl _ (hX (rotCount A u) (Or.inr rfl) η' hη') ?_⟩
    · intro s F j hj Ω hΩ
      exact ((hT q m hhi T R Cst σ s one F j hj Ω hΩ).1).trans hsmall
    · intro s F j hj Ω hΩ
      exact ((hT q m hhi T R Cst σ s one F j hj Ω hΩ).2).trans hsmall
  exact ⟨m0, η, η', hη, hη', fun T R hU => period true q₁ m₁ hap1 hq1lo hq1hi T R hU,
    fun T R hU => period false q₂ m₂ hap2 hq2lo hq2hi T R hU⟩

#print axioms i2_init_holds

end FinalRotors
