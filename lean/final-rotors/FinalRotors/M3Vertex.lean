/-
The first cost estimate: the cost identity at one vertex and the bound of the differences from the weighted
means. The mean of the loss and the mean of the loss between pairs are both
computed; what is left carries the correction of the gradient.
-/
import FinalRotors.M3Cross

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace M3Vertex

/-- A field that grows at most quadratically in the label has a finite weighted mean. -/
theorem summable_wt_quad (Cst σ : ℝ) (hσ : 0 < σ) (s : Scale) (one : Bool) (ζ : ℂ)
    (F : Z2 × Z2 → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hF : ∀ a : Z2 × Z2, Compatible a.1 a.2 → |F a| ≤ L * (1 + M0.nl a.1) ^ 2) :
    Summable fun a : Z2 × Z2 => wt_a Cst σ s one ζ a.1 a.2 * F a := by
  obtain ⟨c, C, hc, hC, hd⟩ := M0.wt_decay Cst σ hσ s one ζ
  obtain ⟨g, g0, gs, M, hM, hb⟩ := M0.pair_bound hc hC hd fun k ℓ => M0.wt_eq_zero Cst σ s one ζ
  refine Summable.of_norm_bounded ((gs.mul_of_nonneg gs g0 g0).mul_left (L * M)) fun a => ?_
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hk : Compatible a.1 a.2
  swap
  · rw [M0.wt_eq_zero Cst σ s one ζ hk, abs_zero, zero_mul]
    exact mul_nonneg (mul_nonneg hL hM) (mul_nonneg (g0 _) (g0 _))
  refine (mul_le_mul_of_nonneg_left (hF a hk) (abs_nonneg _)).trans ?_
  have := mul_le_mul_of_nonneg_left (hb a.1 a.2) hL
  linarith

/-- The weighted mean of the loss, in terms of the means of the two fields and of their product. -/
theorem hasSum_loss {q m : Z2} (T : TorusFields q m) (X : Sys) (lam ζ : ℂ) (x : Z2) (w : Z2 × Z2 → ℝ)
    (h1 : HasSum w 1) (Et At P : Fin 4 → ℝ)
    (hE : ∀ d, HasSum (fun a : Z2 × Z2 => w a * stepVal (T.E ζ a.1) x d) (Et d))
    (hA : ∀ d, HasSum (fun a : Z2 × Z2 => w a * stepVal (T.al ζ a.2) x d) (At d))
    (hP : ∀ d, HasSum (fun a : Z2 × Z2 => w a * (stepVal (T.E ζ a.1) x d * stepVal (T.al ζ a.2) x d)) (P d)) :
    HasSum (fun a : Z2 × Z2 => w a * lossF T X lam ζ x a.1 a.2)
      (∑ d : Fin 4, -(stepVal X.E x d * alphaHalf X x d + stepVal X.E x d * corr lam q m d
          - corr lam q m d * alphaHalf X x d - corr lam q m d ^ 2
          - (stepVal X.E x d - corr lam q m d) * At d
          - (alphaHalf X x d + corr lam q m d) * Et d + P d) / 2) := by
  have h : ∀ d : Fin 4, HasSum (fun a : Z2 × Z2 =>
      -(w a * (stepVal X.E x d * alphaHalf X x d + stepVal X.E x d * corr lam q m d
          - corr lam q m d * alphaHalf X x d - corr lam q m d ^ 2)
        - (stepVal X.E x d - corr lam q m d) * (w a * stepVal (T.al ζ a.2) x d)
        - (alphaHalf X x d + corr lam q m d) * (w a * stepVal (T.E ζ a.1) x d)
        + w a * (stepVal (T.E ζ a.1) x d * stepVal (T.al ζ a.2) x d)) / 2)
      (-(1 * (stepVal X.E x d * alphaHalf X x d + stepVal X.E x d * corr lam q m d
          - corr lam q m d * alphaHalf X x d - corr lam q m d ^ 2)
        - (stepVal X.E x d - corr lam q m d) * At d
        - (alphaHalf X x d + corr lam q m d) * Et d + P d) / 2) := fun d =>
    (((((h1.mul_right _).sub ((hA d).mul_left _)).sub ((hE d).mul_left _)).add (hP d)).neg).div_const 2
  have hs := hasSum_sum (s := Finset.univ) fun d _ => h d
  simp only [one_mul] at hs
  refine hs.congr_fun fun a => ?_
  unfold lossF Eref alphaHalf
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

/-- A product of two convergent real series, summed over pairs. -/
theorem hasSum_prod {α : Type*} {f g : α → ℝ} {a b : ℝ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : α × α => f p.1 * g p.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm (f := f) (g := g)
    (by simpa only [Real.norm_eq_abs] using hf.summable.abs)
    (by simpa only [Real.norm_eq_abs] using hg.summable.abs))

/-- Half the weighted mean of the loss between two references is a covariance. -/
theorem hasSum_pairs {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (x : Z2) (w : Z2 × Z2 → ℝ)
    (h1 : HasSum w 1) (Et At P : Fin 4 → ℝ)
    (hE : ∀ d, HasSum (fun a : Z2 × Z2 => w a * stepVal (T.E ζ a.1) x d) (Et d))
    (hA : ∀ d, HasSum (fun a : Z2 × Z2 => w a * stepVal (T.al ζ a.2) x d) (At d))
    (hP : ∀ d, HasSum (fun a : Z2 × Z2 => w a * (stepVal (T.E ζ a.1) x d * stepVal (T.al ζ a.2) x d)) (P d)) :
    HasSum (fun ab : (Z2 × Z2) × (Z2 × Z2) =>
        w ab.1 * w ab.2 * pairF T ζ x ab.1.1 ab.1.2 ab.2.1 ab.2.2 / 2)
      (∑ d : Fin 4, -(P d - Et d * At d) / 2) := by
  have h : ∀ d : Fin 4, HasSum (fun ab : (Z2 × Z2) × (Z2 × Z2) =>
      -(w ab.1 * (stepVal (T.E ζ ab.1.1) x d * stepVal (T.al ζ ab.1.2) x d) * w ab.2
        + w ab.1 * (w ab.2 * (stepVal (T.E ζ ab.2.1) x d * stepVal (T.al ζ ab.2.2) x d))
        - w ab.1 * stepVal (T.E ζ ab.1.1) x d * (w ab.2 * stepVal (T.al ζ ab.2.2) x d)
        - w ab.1 * stepVal (T.al ζ ab.1.2) x d * (w ab.2 * stepVal (T.E ζ ab.2.1) x d)) / 4)
      (-(P d * 1 + 1 * P d - Et d * At d - At d * Et d) / 4) := fun d =>
    ((((hasSum_prod (hP d) h1).add (hasSum_prod h1 (hP d))).sub (hasSum_prod (hE d) (hA d))).sub
      (hasSum_prod (hA d) (hE d))).neg.div_const 4
  have hs := hasSum_sum (s := Finset.univ) fun d _ => h d
  have e : ∑ d : Fin 4, -(P d * 1 + 1 * P d - Et d * At d - At d * Et d) / 4
      = ∑ d : Fin 4, -(P d - Et d * At d) / 2 := Finset.sum_congr rfl fun d _ => by ring
  rw [e] at hs
  refine hs.congr_fun fun ab => ?_
  unfold pairF
  rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun d _ => by ring

end M3Vertex

open M3Vertex in
theorem m3_vertex_holds : m3_vertex := by
  intro he _ hu hl c0 Cu Cst hc0 hCst
  obtain ⟨CU, hCU, hu⟩ := hu
  obtain ⟨c, hc, hl⟩ := hl
  set K2 : ℝ := max (16 * (CU / c)) 28 with hK2
  have hK28 : 28 ≤ K2 := le_max_right _ _
  have hK16 : 16 * (CU / c) ≤ K2 := le_max_left _ _
  set σ₁ : ℝ := min 1 (1 / (2 * (Cst + 1))) with hσ₁
  have hσ₁pos : 0 < σ₁ := lt_min one_pos (by positivity)
  refine ⟨K2 + 4, σ₁, hσ₁pos, fun σ hσ hσ' => ?_⟩
  have hσ1 : σ ≤ 1 := hσ'.trans (min_le_left _ _)
  have hσC : σ ≤ 1 / (2 * (Cst + 1)) := hσ'.trans (min_le_right _ _)
  have hCs : Cst * σ ^ 2 ≤ 1 / 2 := by
    have h1 : σ * (2 * (Cst + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 hσC
    have h2 : σ ^ 2 ≤ σ := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hCst
    nlinarith
  refine ⟨0, fun one lam q m hAp _ T _ _ θ B X hX x hxB hnB s => ?_⟩
  have hq5 : 5 ≤ ‖toC q‖ := hAp.1
  have hq : q ≠ 0 := by
    rintro rfl
    have h0 : toC (0 : Z2) = 0 := by
      apply Complex.ext <;> simp [toC]
    rw [h0, norm_zero] at hq5
    linarith
  have hNN : 1 ≤ NN q := by
    have e : NN q = ‖toC q‖ ^ 2 := by
      unfold NN
      exact Complex.normSq_eq_norm_sq _
    rw [e]
    nlinarith
  have heps : epsOf lam q m ≤ 2 := by
    have h1 := hAp.2.2.2.1
    have h2 : σ ^ 3 ≤ 1 := pow_le_one₀ hσ.le hσ1
    linarith
  have heps0 : 0 ≤ epsOf lam q m := norm_nonneg _
  set κ : ℝ := epsOf lam q m / NN q with hκ
  have hκ0 : 0 ≤ κ := div_nonneg heps0 (by linarith)
  have hκ2 : κ ≤ 2 := (div_le_self heps0 hNN).trans heps
  have hcorr : ∀ d, |corr lam q m d| ≤ κ := fun d => E1Sync.abs_corr lam hq d
  intro ζ
  -- the fields
  have hwt : ∀ s : Scale, (∀ a : Z2 × Z2, 0 ≤ wt_a Cst σ s one ζ a.1 a.2) ∧
      HasSum (fun a : Z2 × Z2 => wt_a Cst σ s one ζ a.1 a.2) 1 ∧
      ∀ a : Z2 × Z2, wt_a Cst σ s one ζ a.1 a.2 ≤ CU * Wtail (1 / 32) ζ (toC a.1) := by
    intro s'
    have h1 := hu Cst σ hCst hσ hσ1 hCs s' one ζ
    refine ⟨fun a => (h1.1 _ _).1, h1.2.1, fun a => le_trans (le_add_of_nonneg_right
      (mul_nonneg ?_ (norm_nonneg _))) ((h1.2.2.2.2.2 (1 / 32) (Or.inl rfl)).1 a.1 a.2)⟩
    cases s' <;> simp only [sval] <;> first | exact hσ.le | norm_num
  have hsE : ∀ (s : Scale) d, Summable fun a : Z2 × Z2 =>
      wt_a Cst σ s one ζ a.1 a.2 * stepVal (T.E ζ a.1) x d := by
    intro s' d
    obtain ⟨L, hL0, hLb⟩ := M0.lin_E T ζ x d
    exact M3Cross.summable_wt_lin Cst σ hσ s' one ζ (fun k ℓ => (hwt s').1 (k, ℓ)) _ L hL0
      fun a _ => hLb a.1
  have hal : ∀ d, ∃ L : ℝ, 0 ≤ L ∧ ∀ a : Z2 × Z2, Compatible a.1 a.2 →
      |stepVal (T.al ζ a.2) x d| ≤ L * (1 + M0.nl a.1) := by
    intro d
    obtain ⟨L, hL0, hLb⟩ := M0.lin_al T ζ x d
    refine ⟨L * 3, mul_nonneg hL0 (by norm_num), fun a ha => (hLb a.2).trans ?_⟩
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hL0
    have h1 := M0.nl_le_of_compatible ha
    have h2 := M0.nl_nonneg a.1
    linarith
  have hsA : ∀ (s : Scale) d, Summable fun a : Z2 × Z2 =>
      wt_a Cst σ s one ζ a.1 a.2 * stepVal (T.al ζ a.2) x d := by
    intro s' d
    obtain ⟨L, hL0, hLb⟩ := hal d
    exact M3Cross.summable_wt_lin Cst σ hσ s' one ζ (fun k ℓ => (hwt s').1 (k, ℓ)) _ L hL0 hLb
  have hsP : ∀ (s : Scale) d, Summable fun a : Z2 × Z2 =>
      wt_a Cst σ s one ζ a.1 a.2 * (stepVal (T.E ζ a.1) x d * stepVal (T.al ζ a.2) x d) := by
    intro s' d
    obtain ⟨L, hL0, hLb⟩ := hal d
    obtain ⟨L', hL0', hLb'⟩ := M0.lin_E T ζ x d
    refine summable_wt_quad Cst σ hσ s' one ζ _ (L' * L) (mul_nonneg hL0' hL0) fun a ha => ?_
    have h2 := M0.nl_nonneg a.1
    rw [abs_mul]
    refine (mul_le_mul (hLb' a.1) (hLb a ha) (abs_nonneg _)
      (mul_nonneg hL0' (by linarith))).trans (le_of_eq ?_)
    ring
  have hloss := fun s' : Scale => hasSum_loss T X lam ζ x _ (hwt s').2.1 _ _ _
    (fun d => (hsE s' d).hasSum) (fun d => (hsA s' d).hasSum) (fun d => (hsP s' d).hasSum)
  have hpairs := hasSum_pairs T ζ x _ (hwt s).2.1 _ _ _
    (fun d => (hsE s d).hasSum) (fun d => (hsA s d).hasSum) (fun d => (hsP s d).hasSum)
  -- the loss is nonnegative and pays the two differences
  have hedge : ∀ a : Z2 × Z2, Compatible a.1 a.2 →
      0 ≤ lossF T X lam ζ x a.1 a.2 ∧ ∀ d, |stepVal X.E x d - stepVal (T.E ζ a.1) x d|
        + |alphaHalf X x d - stepVal (T.al ζ a.2) x d| ≤ 4 * lossF T X lam ζ x a.1 a.2 + 7 := by
    intro a ha
    have hF := fun d => he q m hq T B lam θ X hX x d hxB (hnB d) a.1 a.2 ha
    have hn : ∀ d, 0 ≤ edgeLoss T X lam ζ x a.1 a.2 d := by
      intro d
      obtain ⟨n, hn⟩ := (hF d).1
      have hn' : edgeLoss T X lam ζ x a.1 a.2 d = n := hn
      rw [hn']
      exact Nat.cast_nonneg _
    have e : lossF T X lam ζ x a.1 a.2 = (∑ d, edgeLoss T X lam ζ x a.1 a.2 d) / 2 := by
      unfold lossF edgeLoss
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    refine ⟨by rw [e]; exact div_nonneg (Finset.sum_nonneg fun d _ => hn d) zero_le_two, fun d => ?_⟩
    have h1 : edgeLoss T X lam ζ x a.1 a.2 d ≤ 2 * lossF T X lam ζ x a.1 a.2 := by
      rw [e]
      have := Finset.single_le_sum (f := fun d' => edgeLoss T X lam ζ x a.1 a.2 d')
        (fun d' _ => hn d') (Finset.mem_univ d)
      linarith
    have p : |stepVal X.E x d - Eref T lam ζ x a.1 d|
        + |alphaHalf X x d - (stepVal (T.al ζ a.2) x d - corr lam q m d)|
        ≤ 2 * edgeLoss T X lam ζ x a.1 a.2 d + 3 := (hF d).2.2.2
    unfold Eref at p
    have hc' := (hcorr d).trans hκ2
    have t1 := abs_sub_le (stepVal X.E x d) (stepVal (T.E ζ a.1) x d + corr lam q m d)
      (stepVal (T.E ζ a.1) x d)
    rw [add_sub_cancel_left] at t1
    have t2 := abs_sub_le (alphaHalf X x d) (stepVal (T.al ζ a.2) x d - corr lam q m d)
      (stepVal (T.al ζ a.2) x d)
    rw [sub_sub_cancel_left, abs_neg] at t2
    linarith
  set D : ℝ := dens32 T X Cst σ one lam ζ x with hD
  have h32 : HasSum (fun a : Z2 × Z2 => wt_a Cst σ .thirtytwo one ζ a.1 a.2 * lossF T X lam ζ x a.1 a.2) D :=
    (hloss .thirtytwo).summable.hasSum
  have hD0 : 0 ≤ D := by
    refine h32.nonneg fun a => ?_
    by_cases ha : Compatible a.1 a.2
    · exact mul_nonneg ((hwt _).1 a) (hedge a ha).1
    · rw [M0.wt_eq_zero Cst σ .thirtytwo one ζ ha, zero_mul]
  -- the mean of the loss with the weight of scale `s` against the broad one
  set M : ℝ := ∑' a : Z2 × Z2, wt_a Cst σ s one ζ a.1 a.2 * lossF T X lam ζ x a.1 a.2 with hM
  have hMs : HasSum (fun a : Z2 × Z2 => wt_a Cst σ s one ζ a.1 a.2 * lossF T X lam ζ x a.1 a.2) M :=
    (hloss s).summable.hasSum
  have hMD : M ≤ CU / c * D := by
    refine hasSum_le (fun a => ?_) hMs (h32.mul_left _)
    by_cases ha : Compatible a.1 a.2
    swap
    · rw [M0.wt_eq_zero Cst σ s one ζ ha, M0.wt_eq_zero Cst σ .thirtytwo one ζ ha, zero_mul, mul_zero]
    have hw : wt_a Cst σ s one ζ a.1 a.2 ≤ CU / c * wt_a Cst σ .thirtytwo one ζ a.1 a.2 := by
      refine ((hwt s).2.2 a).trans ?_
      have h := (le_div_iff₀' hc).2 (hl Cst σ hCst hσ hσ1 hCs one ζ a.1 a.2 ha).1
      calc CU * Wtail (1 / 32) ζ (toC a.1) ≤ CU * (wt_a Cst σ .thirtytwo one ζ a.1 a.2 / c) :=
            mul_le_mul_of_nonneg_left h hCU.le
        _ = CU / c * wt_a Cst σ .thirtytwo one ζ a.1 a.2 := by ring
    refine (mul_le_mul_of_nonneg_right hw (hedge a ha).1).trans (le_of_eq ?_)
    ring
  -- the differences from the means
  have hdiff : ∀ d, |stepVal X.E x d - Etil T Cst σ s one ζ x d|
      + |alphaHalf X x d - altil T Cst σ s one ζ x d| ≤ 4 * M + 7 := by
    intro d
    have mean : ∀ (v : ℝ) (F : Z2 × Z2 → ℝ), Summable (fun a => wt_a Cst σ s one ζ a.1 a.2 * F a) →
        HasSum (fun a => wt_a Cst σ s one ζ a.1 a.2 * (v - F a))
          (v - ∑' a : Z2 × Z2, wt_a Cst σ s one ζ a.1 a.2 * F a) := by
      intro v F hF
      have := ((hwt s).2.1.mul_right v).sub hF.hasSum
      rw [one_mul] at this
      exact this.congr_fun fun a => by ring
    have h1 := mean (stepVal X.E x d) _ (hsE s d)
    have h2 := mean (alphaHalf X x d) _ (hsA s d)
    have hb : HasSum (fun a : Z2 × Z2 => wt_a Cst σ s one ζ a.1 a.2 * |stepVal X.E x d - stepVal (T.E ζ a.1) x d|
          + wt_a Cst σ s one ζ a.1 a.2 * |alphaHalf X x d - stepVal (T.al ζ a.2) x d|)
        ((∑' a : Z2 × Z2, wt_a Cst σ s one ζ a.1 a.2 * |stepVal X.E x d - stepVal (T.E ζ a.1) x d|)
          + ∑' a : Z2 × Z2, wt_a Cst σ s one ζ a.1 a.2 * |alphaHalf X x d - stepVal (T.al ζ a.2) x d|) := by
      have ab : ∀ (F : Z2 × Z2 → ℝ) (t : ℝ), HasSum (fun a => wt_a Cst σ s one ζ a.1 a.2 * F a) t →
          Summable fun a => wt_a Cst σ s one ζ a.1 a.2 * |F a| := by
        intro F t h
        refine h.summable.abs.congr fun a => ?_
        rw [abs_mul, abs_of_nonneg ((hwt s).1 a)]
      exact (ab _ _ h1).hasSum.add (ab _ _ h2).hasSum
    have habs : ∀ (F : Z2 × Z2 → ℝ) (t : ℝ), HasSum (fun a => wt_a Cst σ s one ζ a.1 a.2 * F a) t →
        |t| ≤ ∑' a : Z2 × Z2, wt_a Cst σ s one ζ a.1 a.2 * |F a| := by
      intro F t h
      have e : ∀ a : Z2 × Z2, ‖wt_a Cst σ s one ζ a.1 a.2 * F a‖ = wt_a Cst σ s one ζ a.1 a.2 * |F a| :=
        fun a => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((hwt s).1 a)]
      have := norm_tsum_le_tsum_norm (f := fun a => wt_a Cst σ s one ζ a.1 a.2 * F a)
        (by simpa only [Real.norm_eq_abs] using h.summable.abs)
      rw [h.tsum_eq, Real.norm_eq_abs] at this
      simpa only [e] using this
    have hr : HasSum (fun a : Z2 × Z2 => 4 * (wt_a Cst σ s one ζ a.1 a.2 * lossF T X lam ζ x a.1 a.2)
        + wt_a Cst σ s one ζ a.1 a.2 * 7) (4 * M + 1 * 7) := (hMs.mul_left 4).add ((hwt s).2.1.mul_right 7)
    rw [one_mul] at hr
    refine (add_le_add (habs _ _ h1) (habs _ _ h2)).trans (hasSum_le (fun a => ?_) hb hr)
    by_cases ha : Compatible a.1 a.2
    swap
    · simp [M0.wt_eq_zero Cst σ s one ζ ha]
    have := mul_le_mul_of_nonneg_left ((hedge a ha).2 d) ((hwt s).1 a)
    linarith
  have hsum : (∑ d : Fin 4, (|stepVal X.E x d - Etil T Cst σ s one ζ x d|
      + |alphaHalf X x d - altil T Cst σ s one ζ x d|)) ≤ K2 * (1 + D) := by
    refine (Finset.sum_le_sum fun d _ => hdiff d).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_right hK16 hD0
    push_cast
    linarith
  have hK2D : K2 * (1 + D) ≤ (K2 + 4) * (1 + D) := by linarith
  refine ⟨?_, hsum.trans hK2D⟩
  -- what is left of the identity
  have eid : (∑' a : Z2 × Z2, wt_a Cst σ s one ζ a.1 a.2 * lossF T X lam ζ x a.1 a.2)
      - (∑' ab : (Z2 × Z2) × (Z2 × Z2), wt_a Cst σ s one ζ ab.1.1 ab.1.2 * wt_a Cst σ s one ζ ab.2.1 ab.2.2
          * pairF T ζ x ab.1.1 ab.1.2 ab.2.1 ab.2.2 / 2)
      + (∑ d : Fin 4, (stepVal X.E x d - Etil T Cst σ s one ζ x d)
          * (alphaHalf X x d - altil T Cst σ s one ζ x d) / 2)
      = ∑ d : Fin 4, (corr lam q m d ^ 2 - corr lam q m d
          * ((stepVal X.E x d - Etil T Cst σ s one ζ x d)
            - (alphaHalf X x d - altil T Cst σ s one ζ x d))) / 2 := by
    rw [(hloss s).tsum_eq, hpairs.tsum_eq, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold Etil altil
    ring
  rw [eid]
  have term : ∀ d : Fin 4, |(corr lam q m d ^ 2 - corr lam q m d
        * ((stepVal X.E x d - Etil T Cst σ s one ζ x d)
          - (alphaHalf X x d - altil T Cst σ s one ζ x d))) / 2|
      ≤ κ * (2 + (|stepVal X.E x d - Etil T Cst σ s one ζ x d|
          + |alphaHalf X x d - altil T Cst σ s one ζ x d|)) / 2 := by
    intro d
    rw [abs_div, abs_two]
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    set u := stepVal X.E x d - Etil T Cst σ s one ζ x d
    set v := alphaHalf X x d - altil T Cst σ s one ζ x d
    have e : corr lam q m d ^ 2 - corr lam q m d * (u - v)
        = corr lam q m d * (corr lam q m d - (u - v)) := by ring
    rw [e, abs_mul]
    refine mul_le_mul (hcorr d) ?_ (abs_nonneg _) hκ0
    have t1 := abs_sub (corr lam q m d) (u - v)
    have t2 := abs_sub u v
    have t3 := (hcorr d).trans hκ2
    linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun d _ => term d).trans ?_)
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : (4 : ℝ) * 2 + (∑ d : Fin 4, (|stepVal X.E x d - Etil T Cst σ s one ζ x d|
      + |alphaHalf X x d - altil T Cst σ s one ζ x d|)) ≤ 2 * ((K2 + 4) * (1 + D)) := by
    have := mul_nonneg (show (0 : ℝ) ≤ K2 by linarith) hD0
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 hκ0
  have e : (K2 + 4) * κ * (1 + D) = κ * (2 * ((K2 + 4) * (1 + D))) / 2 := by ring
  push_cast
  rw [e]
  linarith

#print axioms FinalRotors.m3_vertex_holds

end FinalRotors
