/-
The three rows of the trial potential lemma. Each row is a choice of data for the abstract trial potential
(`e3_abstract`): dual vertices with the streams `H_k`, vertices with the potentials `P_ℓ`, and vertices with
midpoints with the fields on both. The potential is chosen for one family of reference fields; this is enough since
streams, potentials and the midpoint fields are determined by their defining equations.
-/
import FinalRotors.E3
import FinalRotors.WtailSums
import FinalRotors.E2bMeans
import FinalRotors.G1a0

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex MeasureTheory

namespace E3Rows

/-! ### Uniqueness of the reference fields -/

theorem eq_of_steps {q : Z2} (hq : q ≠ 0) (F G : Z2 → ℝ) (hF : ∀ x z, F (x + mulG q z) = F x)
    (hG : ∀ x z, G (x + mulG q z) = G x)
    (h : ∀ i x, F (x + unitStep i) - F x = G (x + unitStep i) - G x)
    (mF : ∑ᶠ x ∈ fund q, F x = 0) (mG : ∑ᶠ x ∈ fund q, G x = 0) : F = G := by
  have _ := hF
  have _ := hG
  have c : ∀ x, F x - G x = F 0 - G 0 := by
    intro x
    refine G1a0.lattice_const (fun x => F x - G x) (fun x => ?_) (fun x => ?_) x
    · show F (x + unitStep 0) - G (x + unitStep 0) = F x - G x
      linarith [h 0 x]
    · show F (x + unitStep 1) - G (x + unitStep 1) = F x - G x
      linarith [h 1 x]
  have fin := G1a0.fund_finite hq
  have card : (fin.toFinset.card : ℝ) = NN q := by
    rw [← Set.ncard_eq_toFinset_card _ fin]
    exact_mod_cast G1a0.fund_ncard hq
  have N0 : NN q ≠ 0 := by
    unfold NN
    rw [Ne, Complex.normSq_eq_zero]
    intro e
    refine hq (funext fun i => ?_)
    have re := congrArg Complex.re e
    have im := congrArg Complex.im e
    fin_cases i
    · have : ((q 0 : ℤ) : ℝ) = 0 := by simpa [toC, GaussianInt.toComplex_def] using re
      exact_mod_cast this
    · have : ((q 1 : ℤ) : ℝ) = 0 := by simpa [toC, GaussianInt.toComplex_def] using im
      exact_mod_cast this
  have total : ∑ x ∈ fin.toFinset, (F x - G x) = 0 := by
    rw [Finset.sum_sub_distrib, ← finsum_mem_eq_finite_toFinset_sum F fin,
      ← finsum_mem_eq_finite_toFinset_sum G fin, mF, mG, sub_zero]
  rw [Finset.sum_congr rfl (fun x _ => c x), Finset.sum_const, nsmul_eq_mul, card] at total
  have d0 : F 0 - G 0 = 0 := (mul_eq_zero.1 total).resolve_left N0
  funext x
  linarith [c x]

theorem stream_unique {q : Z2} (hq : q ≠ 0) {F : Fin 2 → Z2 → ℝ} {H H' : Z2 → ℝ} (h : IsStream q F H)
    (h' : IsStream q F H') : H = H' :=
  eq_of_steps hq H H' h.1 h'.1 (fun i x => by rw [h.2.1, h'.2.1]) h.2.2 h'.2.2

theorem pot_unique {q : Z2} (hq : q ≠ 0) {F : Fin 2 → Z2 → ℝ} {P P' : Z2 → ℝ} (h : IsPot q F P)
    (h' : IsPot q F P') : P = P' :=
  eq_of_steps hq P P' h.1 h'.1 (fun i x => by rw [← h.2.1, ← h'.2.1]) h.2.2 h'.2.2

theorem midPos_cases (p : MidPos) : (∃ x, p = vpos x) ∨ (∃ x d, p = mpos x d) := by
  obtain ⟨x, hx⟩ : ∃ x : Z2, ∀ i, x i = p.1 i / 2 := ⟨_, fun _ => rfl⟩
  have two : ∀ i, (2 • x : Z2) i = 2 * x i := fun i => by simp
  have h0 := Int.emod_two_eq_zero_or_one (p.1 0)
  have h1 := Int.emod_two_eq_zero_or_one (p.1 1)
  have e0 := Int.mul_ediv_add_emod (p.1 0) 2
  have e1 := Int.mul_ediv_add_emod (p.1 1) 2
  have x0 := hx 0
  have x1 := hx 1
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · refine Or.inl ⟨x, Subtype.ext (funext fun i => ?_)⟩
    show p.1 i = (2 • x : Z2) i
    rw [two]
    fin_cases i
    · show p.1 0 = 2 * x 0
      omega
    · show p.1 1 = 2 * x 1
      omega
  · refine Or.inr ⟨x, 1, Subtype.ext (funext fun i => ?_)⟩
    show p.1 i = (2 • x : Z2) i + step 1 i
    rw [two]
    fin_cases i
    · show p.1 0 = 2 * x 0 + step 1 0
      have s : step 1 0 = 0 := by simp [step]
      omega
    · show p.1 1 = 2 * x 1 + step 1 1
      have s : step 1 1 = 1 := by simp [step]
      omega
  · refine Or.inr ⟨x, 0, Subtype.ext (funext fun i => ?_)⟩
    show p.1 i = (2 • x : Z2) i + step 0 i
    rw [two]
    fin_cases i
    · show p.1 0 = 2 * x 0 + step 0 0
      have s : step 0 0 = 1 := by simp [step]
      omega
    · show p.1 1 = 2 * x 1 + step 0 1
      have s : step 0 1 = 0 := by simp [step]
      omega
  · rcases p.2 with h | h <;> omega

theorem mid_unique {q m : Z2} {T : TorusFields q m} {R : RotorFields T} {k ℓ : Z2} {U U' : MidPos → ℝ}
    (h : IsMid T R k ℓ U) (h' : IsMid T R k ℓ U') : U = U' := by
  funext p
  rcases midPos_cases p with ⟨x, rfl⟩ | ⟨x, d, rfl⟩
  · rw [h.1, h'.1]
  · rw [h.2, h'.2]

/-! ### Walking in the index -/

/-- A function with unit steps bounded by `B` grows at most by `B` times the distance. -/
theorem lat_walk (f : Z2 → ℝ) (B : ℝ) (h : ∀ j k, |f (k + unitStep j) - f k| ≤ B) (k k' : Z2) :
    |f k' - f k| ≤ 2 * B * ‖toC k' - toC k‖ := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (h 0 0)
  set a : ℤ := k' 0 - k 0 with ha
  set b : ℤ := k' 1 - k 1 with hb
  have w0 := E2bMeans.int_walk (f := fun n : ℤ => f (k + n • unitStep 0)) (B := B)
    (fun n => by rw [add_zsmul, one_zsmul, ← add_assoc]; exact h 0 _) a
  have w1 := E2bMeans.int_walk (f := fun n : ℤ => f (k + a • unitStep 0 + n • unitStep 1)) (B := B)
    (fun n => by rw [add_zsmul, one_zsmul, ← add_assoc]; exact h 1 _) b
  have e : k + a • unitStep 0 + b • unitStep 1 = k' := by
    funext i
    fin_cases i <;> simp [unitStep, ha, hb]
  simp only [zero_zsmul, add_zero] at w0 w1
  rw [e] at w1
  have t := abs_sub_le (f k') (f (k + a • unitStep 0)) (f k)
  have na : |(a : ℝ)| ≤ ‖toC k' - toC k‖ := by
    have := Complex.abs_re_le_norm (toC k' - toC k)
    have e : (toC k' - toC k).re = (a : ℝ) := by
      simp [toC, GaussianInt.toComplex_def, ha]
    rwa [e] at this
  have nb : |(b : ℝ)| ≤ ‖toC k' - toC k‖ := by
    have := Complex.abs_im_le_norm (toC k' - toC k)
    have e : (toC k' - toC k).im = (b : ℝ) := by
      simp [toC, GaussianInt.toComplex_def, hb]
    rwa [e] at this
  have := mul_le_mul_of_nonneg_left na B0
  have := mul_le_mul_of_nonneg_left nb B0
  linarith

/-! ### Constants of one scale and of the tails -/

theorem small {Cst σ : ℝ} (hC : 0 ≤ Cst) (hσ : 0 < σ) (h : σ ≤ 1 / (2 * (Cst + 1))) :
    σ ≤ 1 ∧ Cst * σ ^ 2 ≤ 1 / 2 := by
  have d : 0 < 2 * (Cst + 1) := by linarith
  have m := (le_div_iff₀ d).1 h
  have s1 : σ ≤ 1 := by nlinarith
  refine ⟨s1, ?_⟩
  have : Cst * σ ^ 2 ≤ Cst * σ := by
    refine mul_le_mul_of_nonneg_left ?_ hC
    nlinarith
  nlinarith

theorem tails_Z2 : ∃ Ct : ℝ, ∀ (s : Scale) (γ : ℝ), Allowed s γ → ∀ y : ℂ,
    Summable (fun k : Z2 => Wtail γ y (toC k) * (1 + ‖toC k - y‖) ^ 2) ∧
      ∑' k : Z2, Wtail γ y (toC k) * (1 + ‖toC k - y‖) ^ 2 ≤ Ct := by
  obtain ⟨S1, _, h1⟩ := WtailSums.sum_Z2 (γ := 1 / 32) (by norm_num) 2
  obtain ⟨S2, _, h2⟩ := WtailSums.sum_Z2 (γ := 1) one_pos 2
  refine ⟨max S1 S2, fun s γ hγ y => ?_⟩
  rcases hγ with rfl | ⟨rfl, _⟩
  · exact ⟨(h1 y).1, (h1 y).2.trans (le_max_left _ _)⟩
  · exact ⟨(h2 y).1, (h2 y).2.trans (le_max_right _ _)⟩

theorem tails_Ref : ∃ Ct : ℝ, ∀ (s : Scale) (γ : ℝ), Allowed s γ → ∀ y : ℂ,
    Summable (fun a : Ref => Wtail γ y (toC a.1.1) * (1 + ‖toC a.1.1 - y‖) ^ 2) ∧
      ∑' a : Ref, Wtail γ y (toC a.1.1) * (1 + ‖toC a.1.1 - y‖) ^ 2 ≤ Ct := by
  obtain ⟨S1, _, h1⟩ := WtailSums.sum_Ref (γ := 1 / 32) (by norm_num) 2
  obtain ⟨S2, _, h2⟩ := WtailSums.sum_Ref (γ := 1) one_pos 2
  refine ⟨max S1 S2, fun s γ hγ y => ?_⟩
  rcases hγ with rfl | ⟨rfl, _⟩
  · exact ⟨(h1 y).1, (h1 y).2.trans (le_max_left _ _)⟩
  · exact ⟨(h2 y).1, (h2 y).2.trans (le_max_right _ _)⟩

theorem shift_half (γ : ℝ) (y t : ℂ) : Wtail γ y (t + hhalf) = Wtail γ (y - hhalf) t := by
  unfold Wtail
  have e1 : (t + hhalf).re - y.re = t.re - (y - hhalf).re := by
    rw [Complex.add_re, Complex.sub_re]; ring
  have e2 : (t + hhalf).im - y.im = t.im - (y - hhalf).im := by
    rw [Complex.add_im, Complex.sub_im]; ring
  rw [e1, e2]

theorem norm_hhalf : ‖hhalf‖ ≤ 1 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have r : hhalf.re = 1 / 2 := by simp [hhalf]
  have i : hhalf.im = 1 / 2 := by simp [hhalf]
  rw [r, i]
  norm_num

theorem norm_toC_step (j : Fin 2) : ‖toC (unitStep j)‖ = 1 := by
  fin_cases j <;>
    (rw [Complex.norm_def, Complex.normSq_apply]; simp [toC, unitStep, GaussianInt.toComplex_def])

theorem norm_hhalf_sub (j : Fin 2) : ‖hhalf - toC (unitStep j)‖ ≤ 1 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have r : (hhalf - toC (unitStep j)).re = 1 / 2 - ((unitStep j 0 : ℤ) : ℝ) := by
    simp [hhalf, toC, GaussianInt.toComplex_def]
  have i : (hhalf - toC (unitStep j)).im = 1 / 2 - ((unitStep j 1 : ℤ) : ℝ) := by
    simp [hhalf, toC, GaussianInt.toComplex_def]
  have v : ∀ a : ℤ, a = 0 ∨ a = 1 → |1 / 2 - (a : ℝ)| = 1 / 2 := by
    rintro a (rfl | rfl) <;> norm_num
  have u : ∀ i : Fin 2, unitStep j i = 0 ∨ unitStep j i = 1 := by
    intro i
    fin_cases i <;> fin_cases j <;> simp [unitStep]
  rw [r, i, v _ (u 0), v _ (u 1)]
  norm_num

/-! ### Compatible pairs -/

theorem compat_self (k : Z2) : Compatible k k := fun i => Or.inl (sub_self _)

theorem compat_step (k : Z2) (j : Fin 2) : Compatible (k + unitStep j) k := by
  intro i
  fin_cases i <;> fin_cases j <;> simp [unitStep]

theorem compat_shift {k ℓ : Z2} (h : Compatible k ℓ) (j : Fin 2) :
    Compatible (k + unitStep j) (ℓ + unitStep j) := by
  intro i
  have e : (ℓ + unitStep j) i - (k + unitStep j) i = ℓ i - k i := by
    simp only [Pi.add_apply]; ring
  rw [e]
  exact h i

/-- Two compatible pairs differ by at most `4 C + 4 C |k' - k|` in a function whose unit steps in either label
are bounded by `C`. -/
theorem pair_walk (f : Z2 → Z2 → ℝ) (C : ℝ) (C0 : 0 ≤ C)
    (hk : ∀ k ℓ j, Compatible k ℓ → Compatible (k + unitStep j) ℓ → |f (k + unitStep j) ℓ - f k ℓ| ≤ C)
    (hl : ∀ k ℓ j, Compatible k ℓ → Compatible k (ℓ + unitStep j) → |f k (ℓ + unitStep j) - f k ℓ| ≤ C)
    (k ℓ k' ℓ' : Z2) (h : Compatible k ℓ) (h' : Compatible k' ℓ') :
    |f k' ℓ' - f k ℓ| ≤ 4 * C + 4 * C * ‖toC k' - toC k‖ := by
  have diag : ∀ k ℓ, Compatible k ℓ → |f k ℓ - f k k| ≤ 2 * C := by
    intro k ℓ h
    set μ : Z2 := ![k 0, ℓ 1] with hμ
    have cμ : Compatible k μ := by
      intro i
      fin_cases i
      · exact Or.inl (by simp [hμ])
      · simpa [hμ] using h 1
    have a : |f k μ - f k ℓ| ≤ C := by
      rcases h 0 with h0 | h0
      · have e : μ = ℓ := by
          funext i
          fin_cases i
          · simp [hμ]; omega
          · simp [hμ]
        rw [e, sub_self, abs_zero]
        exact C0
      · have e : ℓ + unitStep 0 = μ := by
          funext i
          fin_cases i
          · simp [hμ, unitStep]; omega
          · simp [hμ, unitStep]
        have := hl k ℓ 0 h (by rw [e]; exact cμ)
        rwa [e] at this
    have b : |f k k - f k μ| ≤ C := by
      rcases h 1 with h1 | h1
      · have e : μ = k := by
          funext i
          fin_cases i
          · simp [hμ]
          · simp [hμ]; omega
        rw [e, sub_self, abs_zero]
        exact C0
      · have e : μ + unitStep 1 = k := by
          funext i
          fin_cases i
          · simp [hμ, unitStep]
          · simp [hμ, unitStep]; omega
        have := hl k μ 1 cμ (by rw [e]; exact compat_self k)
        rwa [e] at this
    have t := abs_sub_le (f k k) (f k μ) (f k ℓ)
    rw [abs_sub_comm (f k ℓ)]
    linarith
  have d := lat_walk (fun k => f k k) (2 * C) (fun j k => by
    have c1 := compat_step k j
    have a := hk k k j (compat_self k) c1
    have b := hl (k + unitStep j) k j c1 (compat_self _)
    have t := abs_sub_le (f (k + unitStep j) (k + unitStep j)) (f (k + unitStep j) k) (f k k)
    show |f (k + unitStep j) (k + unitStep j) - f k k| ≤ 2 * C
    linarith) k k'
  have d1 := diag k ℓ h
  have d2 := diag k' ℓ' h'
  have t1 := abs_sub_le (f k' ℓ') (f k' k') (f k ℓ)
  have t2 := abs_sub_le (f k' k') (f k k) (f k ℓ)
  rw [abs_sub_comm (f k k) (f k ℓ)] at t2
  have e : 2 * (2 * C) * ‖toC k' - toC k‖ = 4 * C * ‖toC k' - toC k‖ := by ring
  linarith

/-! ### Marginals -/

theorem margK_hasSum {w : Z2 × Z2 → ℝ} (hw : Summable w) {g : Z2 → ℂ} {v : ℂ}
    (h : HasSum (fun a : Z2 × Z2 => (w a : ℂ) * g a.1) v) :
    HasSum (fun k => ((∑' ℓ, w (k, ℓ) : ℝ) : ℂ) * g k) v :=
  h.prod_fiberwise fun k =>
    ((Complex.hasSum_ofReal.2 (hw.prod_factor k).hasSum).mul_right (g k))

theorem margL_hasSum {w : Z2 × Z2 → ℝ} (hw : Summable w) {g : Z2 → ℂ} {v : ℂ}
    (h : HasSum (fun a : Z2 × Z2 => (w a : ℂ) * g a.2) v) :
    HasSum (fun ℓ => ((∑' k, w (k, ℓ) : ℝ) : ℂ) * g ℓ) v := by
  have hw' : Summable (w ∘ Prod.swap) := (Equiv.prodComm Z2 Z2).summable_iff.2 hw
  have h' : HasSum (fun a : Z2 × Z2 => ((w ∘ Prod.swap) a : ℂ) * g a.1) v :=
    (Equiv.prodComm Z2 Z2).hasSum_iff.2 h
  exact margK_hasSum hw' h'

end E3Rows

open E3Rows

theorem e3_rowS_of : e3_abstract → e3_sup → weightUpper → weightMeans → e3_rowS := by
  intro ha hs hw hm c0 Cu _
  obtain ⟨Cw, _, hw⟩ := hw
  obtain ⟨CU, hs⟩ := hs
  obtain ⟨Ct, ht⟩ := tails_Z2
  set C1 : ℝ := max Cu 0 with hC1
  have C10 : 0 ≤ C1 := le_max_right _ _
  obtain ⟨C, σ₀, σ₀0, hab⟩ := ha Cw Ct (2 * C1) CU
  refine ⟨max C 0, fun Cst hCst => ⟨min σ₀ (1 / (2 * (Cst + 1))), lt_min σ₀0 (by positivity),
    fun σ hσ hle => ⟨(σ ^ 3)⁻¹, fun one lam q m hA hQ T R hR s θ => ?_⟩⟩⟩
  obtain ⟨s1, s2⟩ := small hCst hσ (hle.trans (min_le_right _ _))
  obtain ⟨q5, _, e1, e2, od, _⟩ := hA
  have hq : q ≠ 0 := by
    rintro rfl
    have : toC (0 : Z2) = 0 := by
      apply Complex.ext <;> simp [toC, GaussianInt.toComplex_def]
    rw [this, norm_zero] at q5
    norm_num at q5
  have C'0 : 0 ≤ max C 0 := le_max_right _ _
  have Q0 : (0 : ℝ) ≤ ‖toC q‖ ^ 2 := sq_nonneg _
  by_cases hex : ∃ H : Z2 → Z2 → ℝ, ∀ k, IsStream q (T.E0 k) (H k)
  swap
  · exact ⟨0, fun p => by simpa using mul_nonneg C'0 Q0, fun H hH => (hex ⟨H, hH⟩).elim⟩
  obtain ⟨H0, hH0⟩ := hex
  have wm := hm Cst σ hCst hσ s1 s2 s
  obtain ⟨φ, φc, φp, φi, φb, φs⟩ := wm
  have mu_eq : ‖I * mu lam q m‖ = epsOf lam q m := by
    rw [norm_mul, Complex.norm_I, one_mul, epsOf]
  set y0 : ℂ := T.c + (starRingEnd ℂ) (toC q) * θ with hy0
  let d : TData Z2 Z2 :=
    { pt := fun p => toC p + hhalf
      nxt := fun j k => k + unitStep j
      t := toC
      tw := toC
      U := H0
      w := fun y k => ∑' ℓ, wt_a Cst σ s one y k ℓ }
  have H : THyp d Cw Ct (2 * C1) CU σ s (toC q) (I * mu lam q m) y0 I := by
    refine
      { Rn := Complex.norm_I
        q5 := q5
        qσ := hQ
        eps_lo := by rw [mu_eq]; exact e1
        eps_hi := by rw [mu_eq]; exact e2
        nxt_inj := fun j => add_left_injective _
        t_nxt := fun j a => toC_add _ _
        tw_nxt := fun j a => toC_add _ _
        near := fun a => by show ‖toC a - toC a‖ ≤ 2; rw [sub_self, norm_zero]; norm_num
        tails := fun γ hγ y => ht s γ hγ y
        w_nonneg := fun y k => tsum_nonneg fun ℓ => ((hw Cst σ hCst hσ s1 s2 s one y).1 k ℓ).1
        w_sum := fun y => ?_
        w_diff := fun y k => (hw Cst σ hCst hσ s1 s2 s one y).2.2.2.1 k
        w_tail := fun γ hγ y k => ((hw Cst σ hCst hσ s1 s2 s one y).2.2.2.2.2 γ hγ).2.1 k
        U_lip := fun a a' p => ?_
        U_sup := fun a p => (hs q m q5 T R).1 a (H0 a) (hH0 a) p
        S := ?_ }
    · have h := (hw Cst σ hCst hσ s1 s2 s one y).2.1
      exact h.prod_fiberwise fun k => (h.summable.prod_factor k).hasSum
    · have w := lat_walk (fun k => H0 k p) C1 (fun j k => by
        exact (hR.stream k j _ _ (hH0 k) (hH0 _) p).trans (le_max_left _ _)) a' a
      show |H0 a p - H0 a' p| ≤ 2 * C1 * (1 + ‖toC a - toC a'‖)
      have : 0 ≤ 2 * C1 := by positivity
      nlinarith
    · have key : ∀ (y : ℂ) (v : ℂ),
          HasSum (fun a : Z2 × Z2 => (wt_a Cst σ s one y a.1 a.2 : ℂ) * (y - toC a.1)) v →
          HasSum (fun k => (d.w y k : ℂ) * (d.t k - y)) (-v) := by
        intro y v h
        have h' : HasSum (fun a : Z2 × Z2 => (wt_a Cst σ s one y a.1 a.2 : ℂ) * (toC a.1 - y)) (-v) :=
          h.neg.congr_fun fun a => by ring
        exact margK_hasSum (w := fun a : Z2 × Z2 => wt_a Cst σ s one y a.1 a.2)
          (g := fun k => toC k - y) (hw Cst σ hCst hσ s1 s2 s one y).2.1.summable h'
      cases one with
      | true =>
        refine Or.inr ⟨?_, fun u => -φ u, fun u => -φ u, φc.neg, φc.neg,
          fun u => congrArg Neg.neg (φp u), fun u => congrArg Neg.neg (φp u),
          by rw [intervalIntegral.integral_neg, φi, neg_zero],
          by rw [intervalIntegral.integral_neg, φi, neg_zero],
          fun u => by rw [abs_neg]; exact (φb u).trans (by norm_num),
          fun u => by rw [abs_neg]; exact (φb u).trans (by norm_num), fun y => ?_⟩
        · have o : |(mu lam q m).re| ≤ σ ^ 2 * epsOf lam q m := by simpa [OffDiag] using od
          rw [mu_eq]
          have e : (I * mu lam q m).im = (mu lam q m).re := by simp
          rwa [e]
        · have h := key y _ (φs y).1
          have e : -((φ y.re : ℂ) + (φ y.im : ℂ) * I) = ((-φ y.re : ℝ) : ℂ) + ((-φ y.im : ℝ) : ℂ) * I := by
            push_cast; ring
          rwa [e] at h
      | false =>
        refine Or.inl fun y => ?_
        have h := key y _ (φs y).2.2.1
        rwa [neg_zero] at h
  obtain ⟨F, Fb, Fe⟩ := hab σ hσ (hle.trans (min_le_left _ _)) Z2 Z2 d s _ _ _ _ H
  refine ⟨F, fun p => (Fb p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) Q0),
    fun H' hH' x => ?_⟩
  have eH : H' = H0 := funext fun k => stream_unique hq (hH' k) (hH0 k)
  subst eH
  have zeq : y0 + (I * mu lam q m) * (starRingEnd ℂ) (I * toC x / toC q) = zetaAt T lam θ x := by
    rw [hy0, zetaAt, Mmap, map_div₀, map_div₀, map_mul, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  have h := Fe (toC x)
  rw [zeq] at h
  have eerr : ‖I * mu lam q m‖ / ‖toC q‖ ^ 2 = epsOf lam q m / NN q := by
    rw [mu_eq, NN, Complex.normSq_eq_norm_sq]
  have eh : (fun p p' : Z2 => I * (d.pt p' - d.pt p) / toC q)
      = fun p p' => I * (toC p' - toC p) / toC q := by
    funext p p'
    show I * ((toC p' + hhalf) - (toC p + hhalf)) / toC q = _
    ring
  rw [eerr, eh] at h
  exact E3.mono h (le_max_left _ _) (div_nonneg (norm_nonneg _) (Complex.normSq_nonneg _))

theorem e3_rowP_of : e3_abstract → e3_sup → weightUpper → weightMeans → e3_rowP := by
  intro ha hs hw hm c0 Cu _
  obtain ⟨Cw, _, hw⟩ := hw
  obtain ⟨CU, hs⟩ := hs
  obtain ⟨Ct, ht⟩ := tails_Z2
  set C1 : ℝ := max Cu 0 with hC1
  have C10 : 0 ≤ C1 := le_max_right _ _
  obtain ⟨C, σ₀, σ₀0, hab⟩ := ha Cw Ct (2 * C1) CU
  refine ⟨max C 0, fun Cst hCst => ⟨min σ₀ (1 / (2 * (Cst + 1))), lt_min σ₀0 (by positivity),
    fun σ hσ hle => ⟨(σ ^ 3)⁻¹, fun one lam q m hA hQ T R hR s θ => ?_⟩⟩⟩
  obtain ⟨s1, s2⟩ := small hCst hσ (hle.trans (min_le_right _ _))
  obtain ⟨q5, _, e1, e2, od, _⟩ := hA
  have hq : q ≠ 0 := by
    rintro rfl
    have : toC (0 : Z2) = 0 := by
      apply Complex.ext <;> simp [toC, GaussianInt.toComplex_def]
    rw [this, norm_zero] at q5
    norm_num at q5
  have C'0 : 0 ≤ max C 0 := le_max_right _ _
  have Q0 : (0 : ℝ) ≤ ‖toC q‖ ^ 2 := sq_nonneg _
  by_cases hex : ∃ P : Z2 → Z2 → ℝ, ∀ ℓ, IsPot q (T.al0 ℓ) (P ℓ)
  swap
  · exact ⟨0, fun p => by simpa using mul_nonneg C'0 Q0, fun P hP => (hex ⟨P, hP⟩).elim⟩
  obtain ⟨P0', hP0⟩ := hex
  obtain ⟨φ, φc, φp, φi, φb, φs⟩ := hm Cst σ hCst hσ s1 s2 s
  set y0 : ℂ := T.c + (starRingEnd ℂ) (toC q) * θ with hy0
  let d : TData Z2 Z2 :=
    { pt := toC
      nxt := fun j ℓ => ℓ + unitStep j
      t := fun ℓ => toC ℓ + hhalf
      tw := fun ℓ => toC ℓ + hhalf
      U := P0'
      w := fun y ℓ => ∑' k, wt_a Cst σ s one y k ℓ }
  have H : THyp d Cw Ct (2 * C1) CU σ s (toC q) (mu lam q m) y0 1 := by
    refine
      { Rn := norm_one
        q5 := q5
        qσ := hQ
        eps_lo := e1
        eps_hi := e2
        nxt_inj := fun j => add_left_injective _
        t_nxt := fun j a => by
          show toC (a + unitStep j) + hhalf = toC a + hhalf + toC (unitStep j)
          rw [toC_add]; ring
        tw_nxt := fun j a => by
          show toC (a + unitStep j) + hhalf = toC a + hhalf + toC (unitStep j)
          rw [toC_add]; ring
        near := fun a => by
          show ‖toC a + hhalf - (toC a + hhalf)‖ ≤ 2
          rw [sub_self, norm_zero]; norm_num
        tails := fun γ hγ y => ?_
        w_nonneg := fun y ℓ => tsum_nonneg fun k => ((hw Cst σ hCst hσ s1 s2 s one y).1 k ℓ).1
        w_sum := fun y => ?_
        w_diff := fun y ℓ => (hw Cst σ hCst hσ s1 s2 s one y).2.2.2.2.1 ℓ
        w_tail := fun γ hγ y ℓ => ((hw Cst σ hCst hσ s1 s2 s one y).2.2.2.2.2 γ hγ).2.2 ℓ
        U_lip := fun a a' p => ?_
        U_sup := fun a p => (hs q m q5 T R).2.1 a (P0' a) (hP0 a) p
        S := ?_ }
    · have h := ht s γ hγ (y - hhalf)
      have e : (fun ℓ : Z2 => Wtail γ y (d.tw ℓ) * (1 + ‖d.tw ℓ - y‖) ^ 2)
          = fun ℓ => Wtail γ (y - hhalf) (toC ℓ) * (1 + ‖toC ℓ - (y - hhalf)‖) ^ 2 := by
        funext ℓ
        show Wtail γ y (toC ℓ + hhalf) * (1 + ‖toC ℓ + hhalf - y‖) ^ 2 = _
        rw [shift_half, show toC ℓ + hhalf - y = toC ℓ - (y - hhalf) by ring]
      rw [e]
      exact h
    · have h := (hw Cst σ hCst hσ s1 s2 s one y).2.1
      have h' : HasSum (fun a : Z2 × Z2 => wt_a Cst σ s one y a.2 a.1) 1 :=
        (Equiv.prodComm Z2 Z2).hasSum_iff.2 h
      exact h'.prod_fiberwise fun ℓ => (h'.summable.prod_factor ℓ).hasSum
    · have w := lat_walk (fun ℓ => P0' ℓ p) C1 (fun j ℓ => by
        exact (hR.pot ℓ j _ _ (hP0 ℓ) (hP0 _) p).trans (le_max_left _ _)) a' a
      show |P0' a p - P0' a' p| ≤ 2 * C1 * (1 + ‖toC a + hhalf - (toC a' + hhalf)‖)
      rw [show toC a + hhalf - (toC a' + hhalf) = toC a - toC a' by ring]
      have : 0 ≤ 2 * C1 := by positivity
      nlinarith
    · have key : ∀ (y : ℂ) (v : ℂ),
          HasSum (fun a : Z2 × Z2 => (wt_a Cst σ s one y a.1 a.2 : ℂ) * (toC a.2 + hhalf - y)) v →
          HasSum (fun ℓ => (d.w y ℓ : ℂ) * (d.t ℓ - y)) v := fun y v h =>
        margL_hasSum (w := fun a : Z2 × Z2 => wt_a Cst σ s one y a.1 a.2)
          (g := fun ℓ => toC ℓ + hhalf - y) (hw Cst σ hCst hσ s1 s2 s one y).2.1.summable h
      cases one with
      | true => exact Or.inl fun y => key y _ (φs y).2.1
      | false =>
        have pc : Continuous fun u => -φ (u + 1 / 2) := (φc.comp (continuous_add_const _)).neg
        have pp : Function.Periodic (fun u => -φ (u + 1 / 2)) 1 := fun u => by
          show -φ (u + 1 + 1 / 2) = -φ (u + 1 / 2)
          rw [add_right_comm, φp]
        have pi : (∫ u in (0 : ℝ)..1, -φ (u + 1 / 2)) = 0 := by
          rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_add_right,
            show (1 : ℝ) + 1 / 2 = 0 + 1 / 2 + 1 by ring, φp.intervalIntegral_add_eq (0 + 1 / 2) 0,
            zero_add 1, φi, neg_zero]
        have pb : ∀ u, |-φ (u + 1 / 2)| ≤ 1 := fun u => by
          rw [abs_neg]; exact (φb _).trans (by norm_num)
        refine Or.inr ⟨?_, fun u => -φ (u + 1 / 2), fun u => -φ (u + 1 / 2), pc, pc, pp, pp, pi, pi,
          pb, pb, fun y => ?_⟩
        · have o : |(mu lam q m).im| ≤ σ ^ 2 * epsOf lam q m := by simpa [OffDiag] using od
          exact o
        · have h := key y _ (φs y).2.2.2
          have e : -(φ (y.re + 1 / 2) : ℂ) - (φ (y.im + 1 / 2) : ℂ) * I
              = ((-φ (y.re + 1 / 2) : ℝ) : ℂ) + ((-φ (y.im + 1 / 2) : ℝ) : ℂ) * I := by
            push_cast; ring
          rwa [e] at h
  obtain ⟨F, Fb, Fe⟩ := hab σ hσ (hle.trans (min_le_left _ _)) Z2 Z2 d s _ _ _ _ H
  refine ⟨F, fun p => (Fb p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) Q0),
    fun P' hP' x => ?_⟩
  have eP : P' = P0' := funext fun ℓ => pot_unique hq (hP' ℓ) (hP0 ℓ)
  subst eP
  have zeq : y0 + mu lam q m * (starRingEnd ℂ) (1 * toC x / toC q) = zetaAt T lam θ x := by
    rw [hy0, zetaAt, Mmap, one_mul]
  have h := Fe (toC x)
  rw [zeq] at h
  have eerr : ‖mu lam q m‖ / ‖toC q‖ ^ 2 = epsOf lam q m / NN q := by
    rw [NN, Complex.normSq_eq_norm_sq, epsOf]
  have eh : (fun p p' : Z2 => (1 : ℂ) * (d.pt p' - d.pt p) / toC q)
      = fun p p' => (toC p' - toC p) / toC q := by
    funext p p'
    show 1 * (toC p' - toC p) / toC q = _
    rw [one_mul]
  rw [eerr, eh] at h
  exact E3.mono h (le_max_left _ _) (div_nonneg (norm_nonneg _) (Complex.normSq_nonneg _))

namespace E3Rows

/-- The periodic part of the step to a midpoint changes linearly with the pair. -/
theorem halfStep_lip {q m : Z2} (T : TorusFields q m) (q5 : 5 ≤ ‖toC q‖) (t t' : Fin 4) (k ℓ k' ℓ' x : Z2)
    (h : Compatible k ℓ) (h' : Compatible k' ℓ') (d : Fin 4) :
    |halfStep T t' k' ℓ' x d - halfStep T t k ℓ x d| ≤ 2 + 2 * ‖toC k' - toC k‖ := by
  have Q0 : 0 < ‖toC q‖ := lt_of_lt_of_le (by norm_num) q5
  have small : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖z / (starRingEnd ℂ) (toC q)‖ ≤ 1 / 5 := by
    intro z hz
    rw [norm_div, RCLike.norm_conj, div_le_iff₀ Q0]
    linarith
  -- one step of `E0`
  have step1 : ∀ j i (y : Z2) (κ : Z2), |T.E0 (κ + unitStep j) i y - T.E0 κ i y| ≤ 2 := by
    intro j i y κ
    have a := T.half κ κ (compat_self κ) i y
    have b := T.half (κ + unitStep j) κ (compat_step κ j) i y
    have c1 : |constField ((toC κ + hhalf - toC κ) / (starRingEnd ℂ) (toC q)) i y| ≤ 1 / 5 := by
      refine (M0.abs_constField_le _ i y).trans (small _ ?_)
      rw [add_sub_cancel_left]
      exact norm_hhalf
    have c2 : |constField ((toC κ + hhalf - toC (κ + unitStep j)) / (starRingEnd ℂ) (toC q)) i y| ≤ 1 / 5 := by
      refine (M0.abs_constField_le _ i y).trans (small _ ?_)
      rw [toC_add, show toC κ + hhalf - (toC κ + toC (unitStep j)) = hhalf - toC (unitStep j) by ring]
      exact norm_hhalf_sub j
    have c1' := abs_le.1 c1
    have c2' := abs_le.1 c2
    rw [abs_le]
    rcases a with a | a <;> rcases b with b | b <;> constructor <;> linarith [c1'.1, c1'.2, c2'.1, c2'.2]
  have walk : ∀ i (y : Z2), |T.E0 k' i y - T.E0 k i y| ≤ 4 * ‖toC k' - toC k‖ := by
    intro i y
    have w := lat_walk (fun κ => T.E0 κ i y) 2 (fun j κ => step1 j i y κ) k k'
    linarith
  have sv : |stepVal (T.E0 k') x d - stepVal (T.E0 k) x d| ≤ 4 * ‖toC k' - toC k‖ := by
    unfold stepVal
    split_ifs
    · exact walk 0 x
    · exact walk 1 x
    · rw [neg_sub_neg, abs_sub_comm]
      exact walk 0 _
    · rw [neg_sub_neg, abs_sub_comm]
      exact walk 1 _
  have pd : |pdir d t' - pdir d t| ≤ 1 := by
    have b : ∀ t : Fin 4, -1 ≤ pdir d t ∧ pdir d t ≤ 0 := by
      intro t
      unfold pdir
      have l : ((d - t : Fin 4).val : ℝ) ≤ 4 := by exact_mod_cast (d - t : Fin 4).isLt.le
      have n : (0 : ℝ) ≤ ((d - t : Fin 4).val : ℝ) := Nat.cast_nonneg _
      constructor <;> linarith
    rw [abs_le]
    constructor <;> linarith [(b t).1, (b t).2, (b t').1, (b t').2]
  have cn : ∀ k ℓ : Z2, Compatible k ℓ →
      |((toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC (step d))).re| ≤ 1 / 5 := by
    intro k ℓ h
    have nz : ‖toC ℓ + hhalf - toC k‖ ≤ 1 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have r : (toC ℓ + hhalf - toC k).re = ((ℓ 0 - k 0 : ℤ) : ℝ) + 1 / 2 := by
        simp [toC, hhalf, GaussianInt.toComplex_def]; ring
      have i : (toC ℓ + hhalf - toC k).im = ((ℓ 1 - k 1 : ℤ) : ℝ) + 1 / 2 := by
        simp [toC, hhalf, GaussianInt.toComplex_def]; ring
      have half : ∀ a : ℤ, a = 0 ∨ a = -1 → |(a : ℝ) + 1 / 2| = 1 / 2 := by
        rintro a (rfl | rfl) <;> norm_num
      rw [r, i, half _ (h 0), half _ (h 1)]
      norm_num
    have ns : ‖toC (step d)‖ = 1 := by
      fin_cases d <;>
        (rw [Complex.norm_def, Complex.normSq_apply]; simp [toC, step, GaussianInt.toComplex_def])
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj, ns, mul_one]
    exact small _ nz
  have c1 := abs_le.1 (cn k ℓ h)
  have c2 := abs_le.1 (cn k' ℓ' h')
  have s' := abs_le.1 sv
  have p' := abs_le.1 pd
  have n0 := norm_nonneg (toC k' - toC k)
  unfold halfStep
  rw [abs_le]
  constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, s'.1, s'.2, p'.1, p'.2]

end E3Rows

theorem e3_rowM_of : e3_abstract → e3_sup → weightUpper → weightMeans → e3_rowM := by
  intro ha hs hw hm c0 Cu _
  obtain ⟨Cw, _, hw⟩ := hw
  obtain ⟨CU, hs⟩ := hs
  obtain ⟨Ct, ht⟩ := tails_Ref
  set C1 : ℝ := max Cu 0 with hC1
  have C10 : 0 ≤ C1 := le_max_right _ _
  obtain ⟨C, σ₀, σ₀0, hab⟩ := ha Cw Ct (4 * C1 + 2) CU
  refine ⟨max C 0, fun Cst hCst => ⟨min σ₀ (1 / (2 * (Cst + 1))), lt_min σ₀0 (by positivity),
    fun σ hσ hle => ⟨(σ ^ 3)⁻¹, fun one lam q m hA hQ T _ _ s θ R hR => ?_⟩⟩⟩
  obtain ⟨s1, s2⟩ := small hCst hσ (hle.trans (min_le_right _ _))
  obtain ⟨q5, _, e1, e2, od, _⟩ := hA
  have C'0 : 0 ≤ max C 0 := le_max_right _ _
  have Q0 : (0 : ℝ) ≤ ‖toC q‖ ^ 2 := sq_nonneg _
  by_cases hex : ∃ U : Ref → MidPos → ℝ, ∀ a, IsMid T R a.1.1 a.1.2 (U a)
  swap
  · exact ⟨0, fun p => by simpa using mul_nonneg C'0 Q0, fun U hU => (hex ⟨U, hU⟩).elim⟩
  obtain ⟨U0, hU0⟩ := hex
  obtain ⟨φ, φc, φp, φi, φb, φs⟩ := hm Cst σ hCst hσ s1 s2 s
  set y0 : ℂ := T.c + (starRingEnd ℂ) (toC q) * θ with hy0
  let d : TData MidPos Ref :=
    { pt := fun p => toC p.1 / 2
      nxt := fun j a => ⟨(a.1.1 + unitStep j, a.1.2 + unitStep j), compat_shift a.2 j⟩
      t := fun a => toC a.1.2 + hhalf
      tw := fun a => toC a.1.1
      U := U0
      w := fun y a => wt_a Cst σ s one y a.1.1 a.1.2 }
  have supp : ∀ (y : ℂ) (a : Z2 × Z2), a ∉ Set.range (Subtype.val : Ref → Z2 × Z2) →
      wt_a Cst σ s one y a.1 a.2 = 0 := by
    intro y a h
    refine ((hw Cst σ hCst hσ s1 s2 s one y).1 a.1 a.2).2 fun c => h ⟨⟨a, c⟩, rfl⟩
  have H : THyp d Cw Ct (4 * C1 + 2) CU σ s (toC q) (mu lam q m) y0 1 := by
    refine
      { Rn := norm_one
        q5 := q5
        qσ := hQ
        eps_lo := e1
        eps_hi := e2
        nxt_inj := fun j a b h => ?_
        t_nxt := fun j a => by
          show toC (a.1.2 + unitStep j) + hhalf = toC a.1.2 + hhalf + toC (unitStep j)
          rw [toC_add]; ring
        tw_nxt := fun j a => toC_add _ _
        near := fun a => ?_
        tails := fun γ hγ y => ht s γ hγ y
        w_nonneg := fun y a => ((hw Cst σ hCst hσ s1 s2 s one y).1 a.1.1 a.1.2).1
        w_sum := fun y => ?_
        w_diff := fun y a => (hw Cst σ hCst hσ s1 s2 s one y).2.2.1 a.1.1 a.1.2
        w_tail := fun γ hγ y a => ((hw Cst σ hCst hσ s1 s2 s one y).2.2.2.2.2 γ hγ).1 a.1.1 a.1.2
        U_lip := fun a a' p => ?_
        U_sup := fun a p => (hs q m q5 T R).2.2 a.1.1 a.1.2 a.2 (U0 a) (hU0 a) p
        S := ?_ }
    · have h1 := congrArg (fun a : Ref => a.1.1) h
      have h2 := congrArg (fun a : Ref => a.1.2) h
      exact Subtype.ext (Prod.ext (add_right_cancel h1) (add_right_cancel h2))
    · show ‖toC a.1.2 + hhalf - toC a.1.1‖ ≤ 2
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have r : (toC a.1.2 + hhalf - toC a.1.1).re = ((a.1.2 0 - a.1.1 0 : ℤ) : ℝ) + 1 / 2 := by
        simp [toC, hhalf, GaussianInt.toComplex_def]; ring
      have i : (toC a.1.2 + hhalf - toC a.1.1).im = ((a.1.2 1 - a.1.1 1 : ℤ) : ℝ) + 1 / 2 := by
        simp [toC, hhalf, GaussianInt.toComplex_def]; ring
      have half : ∀ b : ℤ, b = 0 ∨ b = -1 → |(b : ℝ) + 1 / 2| = 1 / 2 := by
        rintro b (rfl | rfl) <;> norm_num
      rw [r, i, half _ (a.2 0), half _ (a.2 1)]
      norm_num
    · exact (Subtype.val_injective.hasSum_iff (supp y)).2 (hw Cst σ hCst hσ s1 s2 s one y).2.1
    · show |U0 a p - U0 a' p| ≤ (4 * C1 + 2) * (1 + ‖toC a.1.1 - toC a'.1.1‖)
      have V : ∀ x, |R.V a.1.1 a.1.2 x - R.V a'.1.1 a'.1.2 x|
          ≤ 4 * C1 + 4 * C1 * ‖toC a.1.1 - toC a'.1.1‖ := fun x =>
        pair_walk (fun k ℓ => R.V k ℓ x) C1 C10
          (fun k ℓ j h h' => (hR.rot_k k ℓ j h h' x).trans (le_max_left _ _))
          (fun k ℓ j h h' => (hR.rot_l k ℓ j h h' x).trans (le_max_left _ _))
          a'.1.1 a'.1.2 a.1.1 a.1.2 a'.2 a.2
      have n0 := norm_nonneg (toC a.1.1 - toC a'.1.1)
      have e : (4 * C1 + 2) * (1 + ‖toC a.1.1 - toC a'.1.1‖)
          = 4 * C1 + 4 * C1 * ‖toC a.1.1 - toC a'.1.1‖ + (2 + 2 * ‖toC a.1.1 - toC a'.1.1‖) := by ring
      rw [e]
      rcases midPos_cases p with ⟨x, rfl⟩ | ⟨x, δ, rfl⟩
      · rw [(hU0 a).1, (hU0 a').1]
        exact (V x).trans (le_add_of_nonneg_right (by positivity))
      · rw [(hU0 a).2, (hU0 a').2]
        have hs' := halfStep_lip T q5 (R.Ta a'.1.1 a'.1.2 x) (R.Ta a.1.1 a.1.2 x) a'.1.1 a'.1.2 a.1.1 a.1.2 x
          a'.2 a.2 δ
        have t := abs_add_le (R.V a.1.1 a.1.2 x - R.V a'.1.1 a'.1.2 x)
          (halfStep T (R.Ta a.1.1 a.1.2 x) a.1.1 a.1.2 x δ
            - halfStep T (R.Ta a'.1.1 a'.1.2 x) a'.1.1 a'.1.2 x δ)
        rw [show ∀ A B C D : ℝ, A + B - (C + D) = (A - C) + (B - D) by intros; ring]
        exact t.trans (add_le_add (V x) hs')
    · have key : ∀ (y : ℂ) (v : ℂ),
          HasSum (fun a : Z2 × Z2 => (wt_a Cst σ s one y a.1 a.2 : ℂ) * (toC a.2 + hhalf - y)) v →
          HasSum (fun a => (d.w y a : ℂ) * (d.t a - y)) v := by
        intro y v h
        refine (Subtype.val_injective.hasSum_iff
          (f := fun a : Z2 × Z2 => (wt_a Cst σ s one y a.1 a.2 : ℂ) * (toC a.2 + hhalf - y))
          (fun a ha => ?_)).2 h
        rw [supp y a ha, Complex.ofReal_zero, zero_mul]
      cases one with
      | true => exact Or.inl fun y => key y _ (φs y).2.1
      | false =>
        have pc : Continuous fun u => -φ (u + 1 / 2) := (φc.comp (continuous_add_const _)).neg
        have pp : Function.Periodic (fun u => -φ (u + 1 / 2)) 1 := fun u => by
          show -φ (u + 1 + 1 / 2) = -φ (u + 1 / 2)
          rw [add_right_comm, φp]
        have pi : (∫ u in (0 : ℝ)..1, -φ (u + 1 / 2)) = 0 := by
          rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_add_right,
            show (1 : ℝ) + 1 / 2 = 0 + 1 / 2 + 1 by ring, φp.intervalIntegral_add_eq (0 + 1 / 2) 0,
            zero_add 1, φi, neg_zero]
        have pb : ∀ u, |-φ (u + 1 / 2)| ≤ 1 := fun u => by
          rw [abs_neg]; exact (φb _).trans (by norm_num)
        refine Or.inr ⟨?_, fun u => -φ (u + 1 / 2), fun u => -φ (u + 1 / 2), pc, pc, pp, pp, pi, pi,
          pb, pb, fun y => ?_⟩
        · have o : |(mu lam q m).im| ≤ σ ^ 2 * epsOf lam q m := by simpa [OffDiag] using od
          exact o
        · have h := key y _ (φs y).2.2.2
          have e : -(φ (y.re + 1 / 2) : ℂ) - (φ (y.im + 1 / 2) : ℂ) * I
              = ((-φ (y.re + 1 / 2) : ℝ) : ℂ) + ((-φ (y.im + 1 / 2) : ℝ) : ℂ) * I := by
            push_cast; ring
          rwa [e] at h
  obtain ⟨F, Fb, Fe⟩ := hab σ hσ (hle.trans (min_le_left _ _)) MidPos Ref d s _ _ _ _ H
  refine ⟨F, fun p => (Fb p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) Q0),
    fun U' hU' x => ?_⟩
  have eU : U' = U0 := funext fun a => mid_unique (hU' a) (hU0 a)
  subst eU
  have zeq : y0 + mu lam q m * (starRingEnd ℂ) (1 * toC x / toC q) = zetaAt T lam θ x := by
    rw [hy0, zetaAt, Mmap, one_mul]
  have h := Fe (toC x)
  rw [zeq] at h
  have eerr : ‖mu lam q m‖ / ‖toC q‖ ^ 2 = epsOf lam q m / NN q := by
    rw [NN, Complex.normSq_eq_norm_sq, epsOf]
  have eh : (fun p p' : MidPos => (1 : ℂ) * (d.pt p' - d.pt p) / toC q)
      = fun p p' => (toC p'.1 - toC p.1) / (2 * toC q) := by
    funext p p'
    show 1 * (toC p'.1 / 2 - toC p.1 / 2) / toC q = _
    rw [one_mul, ← sub_div, div_div]
  rw [eerr, eh] at h
  exact E3.mono h (le_max_left _ _) (div_nonneg (norm_nonneg _) (Complex.normSq_nonneg _))

end FinalRotors

#print axioms FinalRotors.e3_rowS_of
#print axioms FinalRotors.e3_rowP_of
#print axioms FinalRotors.e3_rowM_of
