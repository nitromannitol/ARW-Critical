/-
Symmetry in final rotors, the cost average lemma (`mainPiece`): the first estimate of the reference average
bounds for both costs. The weights are frozen on each period square (`tileAverage`), the frozen sum is the
periodic function of `weightPhi` at the phase, and `gridSum` averages that function over the square.
-/
import FinalRotors.M1

namespace FinalRotors

namespace MainPiece

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex MeasureTheory
open scoped ENNReal

private theorem one_le_norm_gi {h : Z2} (hh : h ≠ 0) : 1 ≤ ‖toC h‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hh
  have h1 : (1 : ℝ) ≤ |(h i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  refine h1.trans ?_
  fin_cases i
  · simpa [toC] using Complex.abs_re_le_norm (toC h)
  · simpa [toC] using Complex.abs_im_le_norm (toC h)

private theorem mulG_zero_right (q : Z2) : mulG q 0 = 0 := by
  funext i
  fin_cases i <;> simp [mulG]

private theorem square_ncard_pos (c : ℂ) {L : ℝ} (hL : 1 ≤ L) : 0 < (boxAt c L).ncard := by
  rw [Set.ncard_pos (boxAt_finite c L)]
  refine ⟨![⌈c.re - L / 2⌉, ⌈c.im - L / 2⌉], ?_⟩
  have h1 := Int.le_ceil (c.re - L / 2)
  have h2 := Int.ceil_lt_add_one (c.re - L / 2)
  have h3 := Int.le_ceil (c.im - L / 2)
  have h4 := Int.ceil_lt_add_one (c.im - L / 2)
  simp only [boxAt, Set.mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  exact ⟨h1, by linarith, h3, by linarith⟩

private theorem wtail_near {ζ z t : ℂ} (h : ‖z - ζ‖ ≤ 1 / 2) :
    Wtail (1 / 32) z t ≤ 2 * Wtail (1 / 32) ζ t := by
  have hre : |z.re - ζ.re| ≤ 1 / 2 := by simpa using (Complex.abs_re_le_norm (z - ζ)).trans h
  have him : |z.im - ζ.im| ≤ 1 / 2 := by simpa using (Complex.abs_im_le_norm (z - ζ)).trans h
  have h1 : |t.re - ζ.re| ≤ |t.re - z.re| + 1 / 2 :=
    (abs_sub_le t.re z.re ζ.re).trans (add_le_add le_rfl hre)
  have h2 : |t.im - ζ.im| ≤ |t.im - z.im| + 1 / 2 :=
    (abs_sub_le t.im z.im ζ.im).trans (add_le_add le_rfl him)
  have h3 : Real.exp (1 / 32) ≤ 2 := by
    have h32 : |(1 / 32 : ℝ)| = 1 / 32 := abs_of_nonneg (by norm_num)
    have := Real.abs_exp_sub_one_le (x := 1 / 32) (by rw [h32]; norm_num)
    rw [h32] at this
    have := (le_abs_self _).trans this
    linarith
  unfold Wtail
  calc Real.exp (-(1 / 32) * (|t.re - z.re| + |t.im - z.im|))
      ≤ Real.exp (1 / 32 + -(1 / 32) * (|t.re - ζ.re| + |t.im - ζ.im|)) :=
        Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (1 / 32) * Real.exp (-(1 / 32) * (|t.re - ζ.re| + |t.im - ζ.im|)) :=
        Real.exp_add _ _
    _ ≤ 2 * Real.exp (-(1 / 32) * (|t.re - ζ.re| + |t.im - ζ.im|)) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

/-- With the upper half of the weight tail bounds, a weight changes by `O(σ²)` over a distance `4σ³`. -/
private theorem wt_move {C Cst σ : ℝ} {s : Scale} {one : Bool} {k ℓ : Z2} (hC : 0 < C)
    (hσ : 0 < σ) (hσh : σ ≤ 1 / 2)
    (h0 : ∀ ζ, 0 ≤ wt_a Cst σ s one ζ k ℓ)
    (hd : ∀ ζ, DifferentiableAt ℝ (fun z => wt_a Cst σ s one z k ℓ) ζ)
    (hU : ∀ ζ, wt_a Cst σ s one ζ k ℓ
        + sval σ s * ‖fderiv ℝ (fun z => wt_a Cst σ s one z k ℓ) ζ‖ ≤ C * Wtail (1 / 32) ζ (toC k))
    {ζ ζ' : ℂ} (h : ‖ζ' - ζ‖ ≤ 4 * σ ^ 3) :
    wt_a Cst σ s one ζ k ℓ ≤ C * Wtail (1 / 32) ζ (toC k) ∧
    wt_a Cst σ s one ζ' k ℓ ≤ 2 * C * Wtail (1 / 32) ζ (toC k) ∧
    |wt_a Cst σ s one ζ' k ℓ - wt_a Cst σ s one ζ k ℓ|
      ≤ 8 * C * σ ^ 2 * Wtail (1 / 32) ζ (toC k) := by
  have h8 : σ ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ hσ.le hσh 3
  have hr : ‖ζ' - ζ‖ ≤ 1 / 2 := by
    refine h.trans ?_
    norm_num at h8
    linarith
  have hs : σ ≤ sval σ s := by cases s <;> simp only [sval] <;> linarith
  have hW : 0 < Wtail (1 / 32) ζ (toC k) := Real.exp_pos _
  have key : ∀ z ∈ Metric.closedBall ζ ‖ζ' - ζ‖,
      wt_a Cst σ s one z k ℓ ≤ 2 * C * Wtail (1 / 32) ζ (toC k) ∧
      ‖fderiv ℝ (fun z => wt_a Cst σ s one z k ℓ) z‖ ≤ 2 * C * Wtail (1 / 32) ζ (toC k) / σ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h1 := (hU z).trans (mul_le_mul_of_nonneg_left (wtail_near (hz.trans hr)) hC.le)
    have h2 : σ * ‖fderiv ℝ (fun z => wt_a Cst σ s one z k ℓ) z‖
        ≤ sval σ s * ‖fderiv ℝ (fun z => wt_a Cst σ s one z k ℓ) z‖ :=
      mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    have h3 := mul_nonneg (hσ.le.trans hs) (norm_nonneg (fderiv ℝ (fun z => wt_a Cst σ s one z k ℓ) z))
    refine ⟨by linarith, ?_⟩
    rw [le_div_iff₀ hσ]
    have := h0 z
    linarith
  have hmem : ζ ∈ Metric.closedBall ζ ‖ζ' - ζ‖ := Metric.mem_closedBall_self (norm_nonneg _)
  have hmem' : ζ' ∈ Metric.closedBall ζ ‖ζ' - ζ‖ := by rw [Metric.mem_closedBall, dist_eq_norm]
  have mvt := (convex_closedBall ζ ‖ζ' - ζ‖).norm_image_sub_le_of_norm_fderiv_le
    (f := fun z => wt_a Cst σ s one z k ℓ) (fun z _ => hd z) (fun z hz => (key z hz).2) hmem hmem'
  refine ⟨?_, (key ζ' hmem').1, ?_⟩
  · have := mul_nonneg (hσ.le.trans hs)
      (norm_nonneg (fderiv ℝ (fun z => wt_a Cst σ s one z k ℓ) ζ))
    have := hU ζ
    linarith
  · rw [← Real.norm_eq_abs]
    refine mvt.trans ?_
    calc 2 * C * Wtail (1 / 32) ζ (toC k) / σ * ‖ζ' - ζ‖
        ≤ 2 * C * Wtail (1 / 32) ζ (toC k) / σ * (4 * σ ^ 3) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 8 * C * σ ^ 2 * Wtail (1 / 32) ζ (toC k) := by
          field_simp
          ring

/-- The weight of the reference `a` at the site `x`. -/
private noncomputable def wv {q m : Z2} (T : TorusFields q m) (Cst σ : ℝ) (s : Scale) (one : Bool)
    (lam θ : ℂ) (a : Ref) (x : Z2) : ℝ :=
  wt_a Cst σ s one (zetaAt T lam θ x) a.1.1 a.1.2

/-- The exponential weight of the reference `a` at the site `x`. -/
private noncomputable def Wv {q m : Z2} (T : TorusFields q m) (lam θ : ℂ) (a : Ref) (x : Z2) : ℝ :=
  wtailRef (1 / 32) (zetaAt T lam θ x) a

end MainPiece

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex MeasureTheory
open scoped ENNReal

open MainPiece in
theorem mainPiece_holds : mainPiece := by
  intro htile hwsum hup hphi hgrid hF hS hP hR Cst hCst
  obtain ⟨Ct, htile⟩ := htile
  obtain ⟨S0, hwsum⟩ := hwsum
  obtain ⟨C, hC, hup⟩ := hup
  obtain ⟨Cp, hphi⟩ := hphi Cst hCst
  obtain ⟨Cg, hgrid⟩ := hgrid
  have hS0 : 0 ≤ S0 := (tsum_nonneg fun ab : Ref × Ref =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (abs_nonneg _)).trans (hwsum 0).2
  refine ⟨52 * max Ct 0 * (C ^ 2 * S0) + 3 * max Cg 0 * max Cp 0,
    fun σ hσ hσh hcst one q m hq T R lam θ he1 he2 c L hL s => ?_⟩
  have hq1 := one_le_norm_gi hq
  have hq0 : 0 < ‖toC q‖ := by linarith
  have key : ∀ loss : ℂ → Z2 → Z2 × Z2 → Z2 × Z2 → ℝ,
      (∀ (ζ : ℂ) (x z : Z2) (a b : Ref), loss ζ (x + mulG q z) a.1 b.1 = loss 0 x a.1 b.1) →
      (∀ (ζ : ℂ) (x : Z2) (a b : Ref), 0 ≤ loss ζ x a.1 b.1) →
      (∀ a b : Ref, ∑ᶠ x ∈ fund q, loss 0 x a.1 b.1 = mixMass a.1 b.1) →
      |(CsumOf T Cst σ s one lam θ loss (boxAt c L)).toReal / (boxAt c L).ncard
          - msec Cst σ s / NN q|
        ≤ (52 * max Ct 0 * (C ^ 2 * S0) + 3 * max Cg 0 * max Cp 0) * σ ^ 2 / NN q := by
    intro loss hper hnn hmass
    -- the sizes of the period and of the square
    have hqne : toC q ≠ 0 := norm_pos_iff.1 hq0
    have hN : 0 < NN q := Complex.normSq_pos.2 hqne
    have hQL : ‖toC q‖ ≤ σ ^ 6 * L := by
      have h6 : σ ^ (-(6 : ℝ)) = (σ ^ 6)⁻¹ := by
        rw [Real.rpow_neg hσ.le, ← Real.rpow_natCast]
        norm_num
      rwa [h6, inv_mul_le_iff₀ (pow_pos hσ 6)] at hL
    have hσ1 : σ ≤ 1 := by linarith
    have hσ62 : σ ^ 6 ≤ σ ^ 2 := pow_le_pow_of_le_one hσ.le hσ1 (by norm_num)
    have hσ32 : σ ^ 3 ≤ σ ^ 2 := pow_le_pow_of_le_one hσ.le hσ1 (by norm_num)
    have hσ8 : σ ^ 3 ≤ 1 / 8 :=
      (pow_le_pow_left₀ hσ.le hσh 3).trans (by norm_num)
    have hLpos : 0 < L :=
      (mul_pos_iff_of_pos_left (pow_pos hσ 6)).1 (lt_of_lt_of_le hq0 hQL)
    have hqL : ‖toC q‖ ≤ L :=
      hQL.trans (mul_le_of_le_one_left hLpos.le (pow_le_one₀ hσ.le hσ1))
    have hn : (0 : ℝ) < (boxAt c L).ncard := by
      exact_mod_cast square_ncard_pos c (hq1.trans hqL)
    -- the phase
    obtain ⟨μ, hμdef⟩ : ∃ μ : ℂ, μ = mu lam q m / (starRingEnd ℂ) (toC q) := ⟨_, rfl⟩
    have hz : ∀ x, zetaAt T lam θ x
        = T.c + (starRingEnd ℂ) (toC q) * θ + μ * (starRingEnd ℂ) (toC x) := by
      intro x
      simp only [zetaAt, Mmap, hμdef, map_div₀]
      ring
    have hμ : ‖μ‖ * ‖toC q‖ = epsOf lam q m := by
      rw [hμdef, norm_div, Complex.norm_conj, div_mul_cancel₀ _ hq0.ne']
      rfl
    have hμ2 : ‖μ‖ ≤ 2 * σ ^ 3 :=
      ((le_mul_of_one_le_right (norm_nonneg μ) hq1).trans hμ.le).trans he2
    have hmove : ∀ x y : Z2, ‖toC y - toC x‖ ≤ 2 * ‖toC q‖ →
        ‖zetaAt T lam θ y - zetaAt T lam θ x‖ ≤ 4 * σ ^ 3 := by
      intro x y h
      have e : zetaAt T lam θ y - zetaAt T lam θ x = μ * (starRingEnd ℂ) (toC y - toC x) := by
        rw [hz, hz, map_sub]
        ring
      rw [e, norm_mul, Complex.norm_conj]
      calc ‖μ‖ * ‖toC y - toC x‖ ≤ ‖μ‖ * (2 * ‖toC q‖) :=
            mul_le_mul_of_nonneg_left h (norm_nonneg _)
        _ = 2 * epsOf lam q m := by rw [← hμ]; ring
        _ ≤ 4 * σ ^ 3 := by linarith
    obtain ⟨Φ, hΦper, hΦb, hΦlip, hΦint, hΦsum⟩ := hphi σ hσ hσ1 hcst s one
    -- the weights
    have hU := fun ζ => hup Cst σ hCst hσ hσ1 hcst s one ζ
    have hw0 : ∀ a x, 0 ≤ wv T Cst σ s one lam θ a x := fun a x => ((hU _).1 _ _).1
    have hW0 : ∀ a x, 0 < Wv T lam θ a x := fun a x => Real.exp_pos _
    have hmv : ∀ (a : Ref) (x y : Z2), ‖toC y - toC x‖ ≤ 2 * ‖toC q‖ →
        wv T Cst σ s one lam θ a x ≤ C * Wv T lam θ a x ∧
        wv T Cst σ s one lam θ a y ≤ 2 * C * Wv T lam θ a x ∧
        |wv T Cst σ s one lam θ a y - wv T Cst σ s one lam θ a x|
          ≤ 8 * C * σ ^ 2 * Wv T lam θ a x ∧
        Wv T lam θ a y ≤ 2 * Wv T lam θ a x := by
      intro a x y h
      have hm := wt_move (Cst := Cst) (s := s) (one := one) (k := a.1.1) (ℓ := a.1.2) hC hσ hσh
        (fun ζ => ((hU ζ).1 _ _).1) (fun ζ => (hU ζ).2.2.1 _ _)
        (fun ζ => ((hU ζ).2.2.2.2.2 (1 / 32) (Or.inl rfl)).1 _ _) (hmove x y h)
      exact ⟨hm.1, hm.2.1, hm.2.2, wtail_near ((hmove x y h).trans (by linarith))⟩
    have hself : ∀ x : Z2, ‖toC x - toC x‖ ≤ 2 * ‖toC q‖ := fun x => by
      rw [sub_self, norm_zero]
      positivity
    -- the tiles
    have hM0 : ∀ ab : Ref × Ref, 0 ≤ mixMass ab.1.1 ab.2.1 := fun ab => by
      rw [← hmass ab.1 ab.2]
      exact finsum_nonneg fun x => finsum_nonneg fun _ => hnn _ _ _ _
    have htl := htile (Ref × Ref) q hq (fun ab x => loss 0 x ab.1.1 ab.2.1)
      (fun ab x => wv T Cst σ s one lam θ ab.1 x * wv T Cst σ s one lam θ ab.2 x / 2)
      (fun ab x => C ^ 2 * (Wv T lam θ ab.1 x * Wv T lam θ ab.2 x))
      (fun ab => mixMass ab.1.1 ab.2.1) 4 (12 * σ ^ 2) (C ^ 2 * S0)
      (fun ab x => hnn _ _ _ _) (fun ab x z => hper 0 x z ab.1 ab.2) (fun ab => hmass _ _)
      (fun ab x => by
        have h1 := (hmv ab.1 x x (hself x)).1
        have h2 := (hmv ab.2 x x (hself x)).1
        have h12 := mul_le_mul h1 h2 (hw0 _ _) (mul_nonneg hC.le (hW0 _ _).le)
        have h0 := mul_nonneg (hw0 ab.1 x) (hw0 ab.2 x)
        rw [abs_of_nonneg (by positivity)]
        linear_combination h12 + h0 / 2)
      (by norm_num) (by positivity)
      (fun ab x y h => by
        obtain ⟨a1, -, a3, a4⟩ := hmv ab.1 x y h
        obtain ⟨-, b2, b3, b4⟩ := hmv ab.2 x y h
        have hWa := hW0 ab.1 x
        have hWb := hW0 ab.2 x
        refine ⟨?_, ?_⟩
        · have := mul_le_mul a4 b4 (hW0 _ _).le (by positivity)
          have := mul_le_mul_of_nonneg_left this (sq_nonneg C)
          linear_combination this
        · have e : wv T Cst σ s one lam θ ab.1 y * wv T Cst σ s one lam θ ab.2 y / 2
              - wv T Cst σ s one lam θ ab.1 x * wv T Cst σ s one lam θ ab.2 x / 2
              = ((wv T Cst σ s one lam θ ab.1 y - wv T Cst σ s one lam θ ab.1 x)
                    * wv T Cst σ s one lam θ ab.2 y
                  + wv T Cst σ s one lam θ ab.1 x
                    * (wv T Cst σ s one lam θ ab.2 y - wv T Cst σ s one lam θ ab.2 x)) / 2 := by
            ring
          have t1 := mul_le_mul a3 b2 (hw0 _ _) (by positivity)
          have t2 := mul_le_mul a1 b3 (abs_nonneg _) (by positivity)
          rw [e, abs_div, abs_two]
          have t3 := abs_add_le
            ((wv T Cst σ s one lam θ ab.1 y - wv T Cst σ s one lam θ ab.1 x)
              * wv T Cst σ s one lam θ ab.2 y)
            (wv T Cst σ s one lam θ ab.1 x
              * (wv T Cst σ s one lam θ ab.2 y - wv T Cst σ s one lam θ ab.2 x))
          rw [abs_mul, abs_mul, abs_of_nonneg (hw0 ab.2 y), abs_of_nonneg (hw0 ab.1 x)] at t3
          linear_combination t3 / 2 + t1 / 2 + t2 / 2)
      (fun x => by
        have h := hwsum (zetaAt T lam θ x)
        have e : (fun ab : Ref × Ref => C ^ 2 * (Wv T lam θ ab.1 x * Wv T lam θ ab.2 x)
              * mixMass ab.1.1 ab.2.1)
            = fun ab : Ref × Ref => C ^ 2 * (wtailRef (1 / 32) (zetaAt T lam θ x) ab.1
              * wtailRef (1 / 32) (zetaAt T lam θ x) ab.2 * |mixMass ab.1.1 ab.2.1|) := by
          funext ab
          rw [abs_of_nonneg (hM0 ab)]
          simp only [Wv]
          ring
        rw [e, tsum_mul_left]
        exact ⟨h.1.mul_left _, mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)⟩)
      c L hqL
    obtain ⟨hsumm, herr⟩ := htl
    -- the sum of the statement is the tiled sum
    have hCs : (CsumOf T Cst σ s one lam θ loss (boxAt c L)).toReal
        = ∑ᶠ x ∈ boxAt c L, ∑' ab : Ref × Ref, loss 0 x ab.1.1 ab.2.1
            * (wv T Cst σ s one lam θ ab.1 x * wv T Cst σ s one lam θ ab.2 x / 2) := by
      have hpos : ∀ (x : Z2) (ab : Ref × Ref), 0 ≤ loss 0 x ab.1.1 ab.2.1
          * (wv T Cst σ s one lam θ ab.1 x * wv T Cst σ s one lam θ ab.2 x / 2) := fun x ab =>
        mul_nonneg (hnn _ _ _ _) (div_nonneg (mul_nonneg (hw0 _ _) (hw0 _ _)) zero_le_two)
      have hin : ∀ x : Z2, (∑' ab : (Z2 × Z2) × (Z2 × Z2), ENNReal.ofReal
            (wt_a Cst σ s one (zetaAt T lam θ x) ab.1.1 ab.1.2
              * wt_a Cst σ s one (zetaAt T lam θ x) ab.2.1 ab.2.2
              * loss (zetaAt T lam θ x) x ab.1 ab.2 / 2))
          = ENNReal.ofReal (∑' ab : Ref × Ref, loss 0 x ab.1.1 ab.2.1
              * (wv T Cst σ s one lam θ ab.1 x * wv T Cst σ s one lam θ ab.2 x / 2)) := by
        intro x
        have hinj : Function.Injective (fun ab : Ref × Ref => (ab.1.1, ab.2.1)) := by
          intro a b h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
        rw [← hinj.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (hpos x) (hsumm x).1]
        · refine tsum_congr fun ab => ?_
          have e : loss (zetaAt T lam θ x) x ab.1.1 ab.2.1 = loss 0 x ab.1.1 ab.2.1 := by
            simpa [mulG_zero_right] using hper (zetaAt T lam θ x) x 0 ab.1 ab.2
          congr 1
          simp only [e, wv]
          ring
        · intro ab hab
          have h1 : Compatible ab.1.1 ab.1.2 := by
            by_contra h
            apply hab
            simp [((hU (zetaAt T lam θ x)).1 _ _).2 h]
          have h2 : Compatible ab.2.1 ab.2.2 := by
            by_contra h
            apply hab
            simp [((hU (zetaAt T lam θ x)).1 _ _).2 h]
          exact ⟨(⟨ab.1, h1⟩, ⟨ab.2, h2⟩), rfl⟩
      have hfin := boxAt_finite c L
      haveI := hfin.fintype
      unfold CsumOf
      simp only [hin]
      rw [tsum_fintype, finsum_mem_eq_finite_toFinset_sum _ hfin,
        ← Finset.sum_subtype hfin.toFinset (fun x => hfin.mem_toFinset)
          (fun x => ENNReal.ofReal (∑' ab : Ref × Ref, loss 0 x ab.1.1 ab.2.1
              * (wv T Cst σ s one lam θ ab.1 x * wv T Cst σ s one lam θ ab.2 x / 2))),
        ← ENNReal.ofReal_sum_of_nonneg (fun x _ => tsum_nonneg (hpos x)),
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ => tsum_nonneg (hpos x))]
    -- the frozen sum is `Φ` at the phase
    have hPhi : (∑ᶠ x ∈ boxAt c L, ∑' ab : Ref × Ref, mixMass ab.1.1 ab.2.1
          * (wv T Cst σ s one lam θ ab.1 x * wv T Cst σ s one lam θ ab.2 x / 2))
        = ∑ᶠ x ∈ boxAt c L,
            Φ (T.c + (starRingEnd ℂ) (toC q) * θ + μ * (starRingEnd ℂ) (toC x)) := by
      refine finsum_mem_congr rfl fun x _ => ?_
      rw [← hz, ← (hΦsum (zetaAt T lam θ x)).tsum_eq]
      refine tsum_congr fun ab => ?_
      simp only [wv]
      ring
    rw [← hCs, hPhi] at herr
    -- the average of `Φ` over the square
    have hP0 : 0 ≤ max Cp 0 := le_max_right _ _
    have h3L : 1 ≤ σ ^ 3 * (L * ‖μ‖) := by
      have h1 : σ ^ 3 * 1 ≤ σ ^ 3 * (σ ^ 3 * (L * ‖μ‖)) := by
        calc σ ^ 3 * 1 ≤ ‖μ‖ * ‖toC q‖ := by rw [mul_one, hμ]; exact he1
          _ ≤ ‖μ‖ * (σ ^ 6 * L) := mul_le_mul_of_nonneg_left hQL (norm_nonneg _)
          _ = σ ^ 3 * (σ ^ 3 * (L * ‖μ‖)) := by ring
      exact le_of_mul_le_mul_left h1 (pow_pos hσ 3)
    have hLμ : 1 ≤ L * ‖μ‖ :=
      h3L.trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hσ.le hσ1))
    have hgr := hgrid Φ (max Cp 0) (max Cp 0 / σ) hΦper (fun z => (hΦb z).trans (le_max_left _ _))
      (fun z z' => (hΦlip z z').trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_left _ _) hσ.le) (norm_nonneg _)))
      (T.c + (starRingEnd ℂ) (toC q) * θ) μ c L (by linarith) hLμ
    have hm : (∫ z in {z : ℂ | z.re ∈ Set.Ico (0 : ℝ) 1 ∧ z.im ∈ Set.Ico (0 : ℝ) 1}, Φ z)
        = msec Cst σ s := hΦint
    rw [hm] at hgr
    have hG : max Cp 0 / σ * ‖μ‖ + max Cp 0 / (L * ‖μ‖) ≤ 3 * max Cp 0 * σ ^ 2 := by
      have h1 : max Cp 0 / σ * ‖μ‖ ≤ 2 * max Cp 0 * σ ^ 2 := by
        refine (mul_le_mul_of_nonneg_left hμ2 (div_nonneg hP0 hσ.le)).trans (le_of_eq ?_)
        field_simp
      have h2 : max Cp 0 / (L * ‖μ‖) ≤ max Cp 0 * σ ^ 2 := by
        rw [div_le_iff₀ (lt_of_lt_of_le one_pos hLμ), mul_assoc]
        exact le_mul_of_one_le_right hP0
          (h3L.trans (mul_le_mul_of_nonneg_right hσ32 (by positivity)))
      linarith
    have hgr' : |(∑ᶠ x ∈ boxAt c L,
          Φ (T.c + (starRingEnd ℂ) (toC q) * θ + μ * (starRingEnd ℂ) (toC x)))
          - (boxAt c L).ncard * msec Cst σ s|
        ≤ max Cg 0 * (boxAt c L).ncard * (3 * max Cp 0 * σ ^ 2) := by
      refine hgr.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hn.le) hG ?_
        (mul_nonneg (le_max_right _ _) hn.le))
      exact add_nonneg (mul_nonneg (div_nonneg hP0 hσ.le) (norm_nonneg _))
        (div_nonneg hP0 (zero_le_one.trans hLμ))
    have hQ : ‖toC q‖ / L ≤ σ ^ 2 := by
      rw [div_le_iff₀ hLpos]
      exact hQL.trans (mul_le_mul_of_nonneg_right hσ62 hLpos.le)
    have herr' : |(CsumOf T Cst σ s one lam θ loss (boxAt c L)).toReal
          - (∑ᶠ x ∈ boxAt c L,
              Φ (T.c + (starRingEnd ℂ) (toC q) * θ + μ * (starRingEnd ℂ) (toC x))) / NN q|
        ≤ max Ct 0 * 4 * (C ^ 2 * S0) * (12 * σ ^ 2 + σ ^ 2) * (boxAt c L).ncard / NN q := by
      refine herr.trans ?_
      have : 0 ≤ ‖toC q‖ / L := by positivity
      gcongr
      exact le_max_left _ _
    -- the two errors together
    generalize (CsumOf T Cst σ s one lam θ loss (boxAt c L)).toReal = A at herr' ⊢
    generalize (∑ᶠ x ∈ boxAt c L,
      Φ (T.c + (starRingEnd ℂ) (toC q) * θ + μ * (starRingEnd ℂ) (toC x))) = P at herr' hgr'
    have e : A / (boxAt c L).ncard - msec Cst σ s / NN q
        = ((A - P / NN q) + (P - (boxAt c L).ncard * msec Cst σ s) / NN q) / (boxAt c L).ncard := by
      field_simp
      ring
    have h2 := div_le_div_of_nonneg_right hgr' hN.le
    rw [e, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hN]
    refine (add_le_add herr' h2).trans (le_of_eq ?_)
    ring
  refine ⟨key _ ?_ ?_ ?_, key _ ?_ ?_ ?_⟩
  · intro ζ x z a b
    exact (hP q m T R ζ 0 x z a.1.1 a.1.2 b.1.1 b.1.2).1
  · intro ζ x a b
    obtain ⟨n, hn⟩ := (hR q m hq T R ζ x a.1.1 a.1.2 b.1.1 b.1.2 a.2 b.2).1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  · intro a b
    exact hF q m T hq0 0 a.1.1 a.1.2 b.1.1 b.1.2 a.2 b.2
  · intro ζ x z a b
    exact (hP q m T R ζ 0 x z a.1.1 a.1.2 b.1.1 b.1.2).2
  · intro ζ x a b
    obtain ⟨n, hn⟩ := (hR q m hq T R ζ x a.1.1 a.1.2 b.1.1 b.1.2 a.2 b.2).2
    rw [hn]
    exact Nat.cast_nonneg _
  · intro a b
    exact hS q m T R hq0 0 a.1.1 a.1.2 b.1.1 b.1.2 a.2 b.2

end FinalRotors

#print axioms FinalRotors.mainPiece_holds
