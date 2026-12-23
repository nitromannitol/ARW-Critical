/-
Symmetry in final rotors, the initial bound: on one square the trial sums control `𝒜`. The broad test on
the right of the first cost estimate and the second cost estimate is absorbed, first at scale `32`
(resp. `1`), then at `σ`.
-/
import FinalRotors.I2
import FinalRotors.R12

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

namespace I2Absorb

/-- `D` bounded by `C + T` up to a small multiple of itself and of `G`. -/
theorem absorb_self {D C T G e : ℝ} (hD : 0 ≤ D) (he : e ≤ 1 / 2) (h : |D - C - T| ≤ e * (D + G))
    (hG : 0 ≤ G) : D ≤ 2 * C + 2 * |T| + G := by
  have h1 := (abs_le.1 h).2
  have h2 := le_abs_self T
  have h3 : e * D ≤ 1 / 2 * D := mul_le_mul_of_nonneg_right he hD
  have h4 : e * G ≤ 1 / 2 * G := mul_le_mul_of_nonneg_right he hG
  nlinarith

end I2Absorb

theorem i2_absorb_holds : i2_absorb := by
  intro hm hf hmono hA h1c h2c c0 Cu Ct hc0
  obtain ⟨C1st, hc1⟩ := h1c c0 Cu Ct hc0
  obtain ⟨C2st, hc2⟩ := h2c c0 Cu Ct hc0
  refine ⟨max C1st C2st, fun Cst hCst hCst0 => ?_⟩
  obtain ⟨K1, σ1, hσ1, H1⟩ := hc1 Cst (le_trans (le_max_left _ _) hCst) hCst0
  obtain ⟨K2, Cb, hCb, σ2, hσ2, H2⟩ := hc2 Cst (le_trans (le_max_right _ _) hCst) hCst0
  obtain ⟨K3, σ3, hσ3, H3⟩ := hA c0 Cu Cst hc0 hCst0
  obtain ⟨Mc, hMc⟩ := hm Cst hCst0
  obtain ⟨A1, hA1⟩ : ∃ x : ℝ, x = max K1 0 := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ x : ℝ, x = max K2 0 := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ x : ℝ, x = max K3 0 := ⟨_, rfl⟩
  obtain ⟨Mp, hMp⟩ : ∃ x : ℝ, x = max Mc 0 := ⟨_, rfl⟩
  have hA10 : 0 ≤ A1 := by rw [hA1]; exact le_max_right _ _
  have hA20 : 0 ≤ A2 := by rw [hA2]; exact le_max_right _ _
  have hA30 : 0 ≤ A3 := by rw [hA3]; exact le_max_right _ _
  have hMp0 : 0 ≤ Mp := by rw [hMp]; exact le_max_right _ _
  -- the constants of the four bounds, in units of `S² / N`
  obtain ⟨V, hV⟩ : ∃ x : ℝ, x = (Mp + A3) * 81 := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  obtain ⟨B32, hB32⟩ : ∃ x : ℝ, x = 2 * V + 2 + 81 := ⟨_, rfl⟩
  have hB320 : 0 ≤ B32 := by rw [hB32]; positivity
  obtain ⟨Bf, hBf⟩ : ∃ x : ℝ, x = V + 1 + A1 * (B32 + 81) := ⟨_, rfl⟩
  have hBf0 : 0 ≤ Bf := by rw [hBf]; positivity
  obtain ⟨B1, hB1⟩ : ∃ x : ℝ, x = 2 * V + 2 + (B32 + 81) := ⟨_, rfl⟩
  have hB10 : 0 ≤ B1 := by rw [hB1]; positivity
  obtain ⟨Bs, hBs⟩ : ∃ x : ℝ, x = V + 1 + A2 * (B1 + B32 + 81) := ⟨_, rfl⟩
  have hBs0 : 0 ≤ Bs := by rw [hBs]; positivity
  refine ⟨Bf + Bs, max 1 Cb, ?_⟩
  refine ⟨min (min σ1 (min σ2 σ3)) (min (1 / (2 * (Cst + 1))) (min (1 / (2 * (A1 + 1))) (1 / (2 * (A2 + 1))))),
    lt_min (lt_min hσ1 (lt_min hσ2 hσ3))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))), fun σ hσ hσle => ?_⟩
  have hs1 : σ ≤ σ1 := hσle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 : σ ≤ σ2 := hσle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hs3 : σ ≤ σ3 := hσle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hs4 : σ ≤ 1 / (2 * (Cst + 1)) := hσle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs5 : σ ≤ 1 / (2 * (A1 + 1)) :=
    hσle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hs6 : σ ≤ 1 / (2 * (A2 + 1)) :=
    hσle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have small : ∀ a : ℝ, 0 ≤ a → σ ≤ 1 / (2 * (a + 1)) → σ ≤ 1 ∧ a * σ ^ 2 ≤ 1 / 2 := by
    intro a ha h
    rw [le_div_iff₀ (by positivity)] at h
    have h3 : σ * (2 * (a + 1)) = 2 * (a * σ) + 2 * σ := by ring
    have h4 : 0 ≤ a * σ := mul_nonneg ha hσ.le
    have h1 : σ ≤ 1 := by linarith only [h, h3, h4, hσ]
    have h2 : σ ^ 2 ≤ σ := by rw [sq]; exact mul_le_of_le_one_left hσ.le h1
    have h5 := mul_le_mul_of_nonneg_left h2 ha
    exact ⟨h1, by linarith only [h, h3, h5, hσ]⟩
  obtain ⟨hσle1, hCσ⟩ := small Cst hCst0 hs4
  have hA1σ := (small A1 hA10 hs5).2
  have hA2σ := (small A2 hA20 hs6).2
  have hσsq : σ ^ 2 ≤ 1 := pow_le_one₀ hσ.le hσle1
  obtain ⟨Q1, G1⟩ := H1 σ hσ hs1
  obtain ⟨Q2, G2⟩ := H2 σ hσ hs2
  obtain ⟨Q3, G3⟩ := H3 σ hσ hs3
  refine ⟨max Q1 (max Q2 Q3), fun one lam q m happ hQ T R hU => ?_⟩
  have g1 := G1 one lam q m happ (le_trans (le_max_left _ _) hQ) T R hU
  have g2 := G2 one lam q m happ (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hQ) T R hU
  have g3 := G3 one lam q m happ (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hQ) T R hU
  intro θ c S hMS h6S htr X hX hT
  have hq5 : (5 : ℝ) ≤ ‖toC q‖ := happ.1
  have hqpos : 0 < ‖toC q‖ := by linarith
  have hN : 0 < NN q := by
    rw [NN, Complex.normSq_eq_norm_sq]; positivity
  have hqS : ‖toC q‖ ≤ S := le_trans (le_mul_of_one_le_left hqpos.le (le_max_left _ _)) hMS
  have hCbS : Cb * ‖toC q‖ ≤ S := le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hqpos.le) hMS
  have hS5 : (5 : ℝ) ≤ S := hq5.trans hqS
  have hS0 : (0 : ℝ) ≤ S := by linarith
  set U : ℝ := S ^ 2 / NN q with hUdef
  have hU0 : 0 ≤ U := by positivity
  obtain ⟨_, hmsec1, hmsec32⟩ := hMc σ hσ hσle1 (by linarith)
  have hmsecs := (hMc σ hσ hσle1 (by linarith)).1
  -- the squares
  have hsys : ∀ L : ℝ, L ≤ 10 * S → IsSystem (boxAt c L) lam θ X := fun L hL =>
    hmono _ _ lam θ X (boxAt_mono c hL) hX
  have hncard : ∀ L : ℝ, 1 ≤ L → L ≤ 8 * S → ((boxAt c L).ncard : ℝ) ≤ 81 * S ^ 2 := by
    intro L hL hL8
    refine (R1.ncard_boxAt_le c (by linarith)).trans ?_
    have h9 : L + 1 ≤ 9 * S := by linarith only [hL8, hS5]
    refine (pow_le_pow_left₀ (by linarith only [hL]) h9 2).trans_eq ?_
    ring
  have hncpos : ∀ L : ℝ, 1 ≤ L → (0 : ℝ) < (boxAt c L).ncard := by
    intro L hL
    have : (boxAt c L).Nonempty := by
      refine ⟨![⌈c.re - L / 2⌉, ⌈c.im - L / 2⌉], ?_⟩
      have a1 := Int.le_ceil (c.re - L / 2)
      have a2 := Int.ceil_lt_add_one (c.re - L / 2)
      have b1 := Int.le_ceil (c.im - L / 2)
      have b2 := Int.ceil_lt_add_one (c.im - L / 2)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
    exact_mod_cast (Set.ncard_pos (boxAt_finite c L)).2 this
  have hGn : ∀ L : ℝ, 1 ≤ L → L ≤ 8 * S → ((boxAt c L).ncard : ℝ) / NN q ≤ 81 * U := by
    intro L hL hL8
    rw [hUdef, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hncard L hL hL8) hN.le
  -- the losses on a square
  obtain ⟨Df, hDf⟩ : ∃ D : Scale → Set Z2 → ℝ≥0∞, ∀ s Ω,
      D s Ω = DsumOf T Cst σ s one lam θ (fun ζ x k ℓ => lossF T X lam ζ x k ℓ) Ω := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Ds, hDs⟩ : ∃ D : Scale → Set Z2 → ℝ≥0∞, ∀ s Ω,
      D s Ω = DsumOf T Cst σ s one lam θ (fun ζ x k ℓ => lossS T R X lam ζ x k ℓ) Ω := ⟨_, fun _ _ => rfl⟩
  have hfin : ∀ (s : Scale) (L : ℝ), Df s (boxAt c L) ≠ ⊤ ∧ Ds s (boxAt c L) ≠ ⊤ := by
    intro s L
    have := hf Cu q m hqpos T R hU X Cst σ hσ hCst0 hCσ s one lam θ (boxAt c L) (boxAt_finite c L)
    rw [hDf, hDs]
    exact ⟨this.1, this.2.1⟩
  -- the pairs of references
  have hCle : ∀ (s : Scale) (L t : ℝ), ‖toC q‖ ≤ L → σ ^ (-(6 : ℝ)) * ‖toC q‖ ≤ L → L ≤ 8 * S →
      σ ^ 2 ≤ t → msec Cst σ s ≤ Mp * t →
      (CsumOf T Cst σ s one lam θ (fun ζ x a b => pairF T ζ x a.1 a.2 b.1 b.2) (boxAt c L)).toReal
          ≤ V * t * U ∧
      (CsumOf T Cst σ s one lam θ (fun ζ x a b => pairS T R ζ x a.1 a.2 b.1 b.2) (boxAt c L)).toReal
          ≤ V * t * U := by
    intro s L t hqL h6L hL8 ht hms
    have hL1 : (1 : ℝ) ≤ L := by linarith
    have ht0 : 0 ≤ t := le_trans (sq_nonneg σ) ht
    have key : ∀ C : ℝ, |C / (boxAt c L).ncard - msec Cst σ s / NN q| ≤ K3 * σ ^ 2 / NN q →
        C ≤ V * t * U := by
      intro C h
      have h1 := (abs_le.1 h).2
      have h2 : C / (boxAt c L).ncard ≤ (Mp + A3) * t / NN q := by
        have h3 : C / (boxAt c L).ncard ≤ (msec Cst σ s + K3 * σ ^ 2) / NN q := by
          rw [add_div]; linarith
        refine h3.trans (div_le_div_of_nonneg_right ?_ hN.le)
        have h4 : K3 * σ ^ 2 ≤ A3 * t :=
          (mul_le_mul_of_nonneg_right (by rw [hA3]; exact le_max_left _ _) (sq_nonneg σ)).trans
            (mul_le_mul_of_nonneg_left ht hA30)
        rw [add_mul]
        exact add_le_add hms h4
      rw [div_le_iff₀ (hncpos L hL1)] at h2
      refine h2.trans ?_
      have h5 : (Mp + A3) * t / NN q * (boxAt c L).ncard ≤ (Mp + A3) * t / NN q * (81 * S ^ 2) :=
        mul_le_mul_of_nonneg_left (hncard L hL1 hL8) (div_nonneg (mul_nonneg (by positivity) ht0) hN.le)
      refine h5.trans (le_of_eq ?_)
      rw [hV, hUdef]; ring
    have h := (g3 θ c L hqL).1 h6L s
    exact ⟨key _ h.1, key _ h.2⟩
  -- the ordinary test at `32` and at `σ`, on the squares `4 B₀` and `8 B₀`
  have hford : ∀ j ∈ ({4, 8} : Finset ℕ),
      (Df .thirtytwo (boxAt c (j * S))).toReal ≤ B32 * U ∧
      (Df .sharp (boxAt c (j * S))).toReal ≤ Bf * σ ^ 2 * U := by
    intro j hj
    have hj48 : (4 : ℝ) ≤ j ∧ (j : ℝ) ≤ 8 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> norm_num
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = j * S := ⟨_, rfl⟩
    rw [← hL]
    have hL4 : 4 * S ≤ L := by rw [hL]; exact mul_le_mul_of_nonneg_right hj48.1 hS0
    have hL8 : L ≤ 8 * S := by rw [hL]; exact mul_le_mul_of_nonneg_right hj48.2 hS0
    have hSL : S ≤ L := by linarith
    have hqL : ‖toC q‖ ≤ L := hqS.trans hSL
    have h6L : σ ^ (-(6 : ℝ)) * ‖toC q‖ ≤ L := h6S.trans hSL
    have hL1 : (1 : ℝ) ≤ L := by linarith
    set Ω : Finset Z2 := (boxAt_finite c L).toFinset with hΩdef
    have hΩ : (Ω : Set Z2) = boxAt c L := (boxAt_finite c L).coe_toFinset
    have hG := hGn L hL1 hL8
    have hG0 : (0 : ℝ) ≤ (boxAt c L).ncard / NN q := div_nonneg (Nat.cast_nonneg _) hN.le
    have hsysL := hsys (L + 2) (by linarith)
    have hTb : ∀ (s : Scale) (F : TrialFields T R Cst σ Ct s one lam θ), |F.TsumF X Ω| ≤ σ ^ 2 * U := by
      intro s F
      have h := hT s F j hj Ω (by rw [← hL]; exact hΩ)
      rw [hUdef, ← mul_div_assoc]
      exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) h
    obtain ⟨F32⟩ := htr .thirtytwo
    obtain ⟨Fs⟩ := htr .sharp
    have e32 := g1 θ c L hqL X hsysL Ω hΩ.subset .thirtytwo (Or.inr rfl) F32
    have es := g1 θ c L hqL X hsysL Ω hΩ.subset .sharp (Or.inl rfl) Fs
    rw [hΩ] at e32 es
    simp only [← hDf] at e32 es
    have h32 : (Df .thirtytwo (boxAt c L)).toReal ≤ B32 * U := by
      have hCb32 := (hCle .thirtytwo L 1 hqL h6L hL8 hσsq (by
        rw [mul_one]; exact hmsec32.trans (by rw [hMp]; exact le_max_left _ _))).1
      have hle : K1 * σ ^ 2 ≤ A1 * σ ^ 2 := mul_le_mul_of_nonneg_right (by rw [hA1]; exact le_max_left _ _) (sq_nonneg σ)
      have := I2Absorb.absorb_self (D := (Df .thirtytwo (boxAt c L)).toReal) ENNReal.toReal_nonneg hA1σ
        (e32.trans (mul_le_mul_of_nonneg_right hle (add_nonneg ENNReal.toReal_nonneg hG0))) hG0
      have hTU : |F32.TsumF X Ω| ≤ U := (hTb _ F32).trans (mul_le_of_le_one_left hU0 hσsq)
      have e : B32 * U = 2 * (V * 1 * U) + 2 * U + 81 * U := by rw [hB32]; ring
      linarith only [this, hCb32, hTU, hG, e]
    refine ⟨h32, ?_⟩
    have hCbs := (hCle .sharp L (σ ^ 2) hqL h6L hL8 le_rfl
      (hmsecs.trans (mul_le_mul_of_nonneg_right (by rw [hMp]; exact le_max_left _ _) (sq_nonneg σ)))).1
    have h1 := (abs_le.1 es).2
    have h2 := (le_abs_self (Fs.TsumF X Ω)).trans (hTb _ Fs)
    have hle : K1 * σ ^ 2 ≤ A1 * σ ^ 2 :=
      mul_le_mul_of_nonneg_right (by rw [hA1]; exact le_max_left _ _) (sq_nonneg σ)
    have h3 : K1 * σ ^ 2 * ((Df .thirtytwo (boxAt c L)).toReal + (boxAt c L).ncard / NN q)
        ≤ A1 * σ ^ 2 * (B32 * U + 81 * U) :=
      (mul_le_mul_of_nonneg_right hle (add_nonneg ENNReal.toReal_nonneg hG0)).trans
        (mul_le_mul_of_nonneg_left (add_le_add h32 hG) (mul_nonneg hA10 (sq_nonneg σ)))
    have h4 : (Df .sharp (boxAt c L)).toReal
        ≤ V * σ ^ 2 * U + σ ^ 2 * U + A1 * σ ^ 2 * (B32 * U + 81 * U) := by linarith
    refine h4.trans (le_of_eq ?_)
    rw [hBf]; ring
  -- the stack test on `4 B₀`
  have h4 := hford 4 (by simp)
  have h8 := hford 8 (by simp)
  simp only [Nat.cast_ofNat] at h4 h8
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 4 * S := ⟨_, rfl⟩
  rw [← hL] at h4 ⊢
  have hL8 : L ≤ 8 * S := by linarith
  have hqL : ‖toC q‖ ≤ L := by linarith
  have h6L : σ ^ (-(6 : ℝ)) * ‖toC q‖ ≤ L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  set Ω : Finset Z2 := (boxAt_finite c L).toFinset with hΩdef
  have hΩ : (Ω : Set Z2) = boxAt c L := (boxAt_finite c L).coe_toFinset
  have hG := hGn L hL1 hL8
  have hG0 : (0 : ℝ) ≤ (boxAt c L).ncard / NN q := div_nonneg (Nat.cast_nonneg _) hN.le
  have hsysP := hsys (L + 2 * Cb * ‖toC q‖ + 2) (by linarith)
  have hplus : (Df .thirtytwo (boxAt c (L + 2 * Cb * ‖toC q‖))).toReal ≤ B32 * U := by
    refine le_trans (ENNReal.toReal_mono (hfin .thirtytwo (8 * S)).1 ?_) h8.1
    rw [hDf, hDf]
    exact ENNReal.tsum_mono_subtype (fun x => ∑' a : Z2 × Z2, ENNReal.ofReal
      (wt_a Cst σ .thirtytwo one (zetaAt T lam θ x) a.1 a.2 * lossF T X lam (zetaAt T lam θ x) x a.1 a.2))
      (boxAt_mono c (by linarith))
  have hplus0 : 0 ≤ (Df .thirtytwo (boxAt c (L + 2 * Cb * ‖toC q‖))).toReal := ENNReal.toReal_nonneg
  have hTb : ∀ (s : Scale) (F : TrialFields T R Cst σ Ct s one lam θ), |F.TsumS X Ω| ≤ σ ^ 2 * U := by
    intro s F
    have h := hT s F 4 (by simp) Ω (by rw [Nat.cast_ofNat, ← hL]; exact hΩ)
    rw [hUdef, ← mul_div_assoc]
    exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) h
  obtain ⟨F1⟩ := htr .one
  obtain ⟨Fs⟩ := htr .sharp
  have e1 := g2 θ c L hqL X hsysP Ω hΩ.subset .one (Or.inr rfl) F1
  have es := g2 θ c L hqL X hsysP Ω hΩ.subset .sharp (Or.inl rfl) Fs
  rw [hΩ] at e1 es
  simp only [← hDf, ← hDs] at e1 es
  have hle : K2 * σ ^ 2 ≤ A2 * σ ^ 2 :=
    mul_le_mul_of_nonneg_right (by rw [hA2]; exact le_max_left _ _) (sq_nonneg σ)
  have h1b : (Ds .one (boxAt c L)).toReal ≤ B1 * U := by
    have hCb1 := (hCle .one L 1 hqL h6L hL8 hσsq (by
      rw [mul_one]; exact hmsec1.trans (by rw [hMp]; exact le_max_left _ _))).2
    have e1' : |(Ds .one (boxAt c L)).toReal
          - (CsumOf T Cst σ .one one lam θ (fun ζ x a b => pairS T R ζ x a.1 a.2 b.1 b.2) (boxAt c L)).toReal
          - F1.TsumS X Ω|
        ≤ A2 * σ ^ 2 * ((Ds .one (boxAt c L)).toReal
          + ((Df .thirtytwo (boxAt c (L + 2 * Cb * ‖toC q‖))).toReal + (boxAt c L).ncard / NN q)) := by
      refine e1.trans ?_
      rw [← add_assoc]
      exact mul_le_mul_of_nonneg_right hle
        (add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hG0)
    have := I2Absorb.absorb_self (D := (Ds .one (boxAt c L)).toReal) ENNReal.toReal_nonneg hA2σ e1'
      (add_nonneg hplus0 hG0)
    have hTU : |F1.TsumS X Ω| ≤ U := (hTb _ F1).trans (mul_le_of_le_one_left hU0 hσsq)
    have e : B1 * U = 2 * (V * 1 * U) + 2 * U + (B32 * U + 81 * U) := by rw [hB1]; ring
    linarith only [this, hCb1, hTU, hG, hplus, e]
  have hsb : (Ds .sharp (boxAt c L)).toReal ≤ Bs * σ ^ 2 * U := by
    have hCbs := (hCle .sharp L (σ ^ 2) hqL h6L hL8 le_rfl
      (hmsecs.trans (mul_le_mul_of_nonneg_right (by rw [hMp]; exact le_max_left _ _) (sq_nonneg σ)))).2
    have h1 := (abs_le.1 es).2
    have h2 := (le_abs_self (Fs.TsumS X Ω)).trans (hTb _ Fs)
    have h3 : K2 * σ ^ 2 * ((Ds .one (boxAt c L)).toReal
          + (Df .thirtytwo (boxAt c (L + 2 * Cb * ‖toC q‖))).toReal + (boxAt c L).ncard / NN q)
        ≤ A2 * σ ^ 2 * (B1 * U + B32 * U + 81 * U) :=
      (mul_le_mul_of_nonneg_right hle
          (add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hG0)).trans
        (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1b hplus) hG) (mul_nonneg hA20 (sq_nonneg σ)))
    have h4' : (Ds .sharp (boxAt c L)).toReal
        ≤ V * σ ^ 2 * U + σ ^ 2 * U + A2 * σ ^ 2 * (B1 * U + B32 * U + 81 * U) := by linarith
    refine h4'.trans (le_of_eq ?_)
    rw [hBs]; ring
  -- together
  have hftop := (hfin .sharp L).1
  have hstop := (hfin .sharp L).2
  have hAs : Asum T R X Cst σ one lam θ (boxAt c L) = Df .sharp (boxAt c L) + Ds .sharp (boxAt c L) := by
    rw [hDf, hDs]; rfl
  rw [hAs]
  rw [← ENNReal.ofReal_toReal hftop, ← ENNReal.ofReal_toReal hstop,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (add_le_add h4.2 hsb).trans (le_of_eq ?_)
  rw [hUdef]; ring

#print axioms i2_absorb_holds

end FinalRotors
