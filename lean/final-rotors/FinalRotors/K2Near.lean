/-
Symmetry in final rotors, the half error lemma: where the stack loss against a reference with
`k = k_*` vanishes, `E` and `rf` are within a bounded distance of the references without loss and of the
weighted means `Ẽ` and `rf̃`.
-/
import FinalRotors.K2
import FinalRotors.WtailSums
import FinalRotors.E1Sync

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace K2Near

/-- A function on the lattice that changes by at most one along a unit step along one coordinate. -/
theorem lip_line (f : Z2 → ℝ) (j : Fin 2) (h : ∀ k, |f (k + unitStep j) - f k| ≤ 1) (k : Z2) (n : ℤ) :
    |f (k + n • unitStep j) - f k| ≤ |(n : ℝ)| := by
  have up : ∀ (m : ℕ) (k : Z2), |f (k + (m : ℤ) • unitStep j) - f k| ≤ m := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      have e : k + ((m + 1 : ℕ) : ℤ) • unitStep j = (k + (m : ℤ) • unitStep j) + unitStep j := by
        push_cast
        rw [add_smul, one_smul, add_assoc]
      rw [e]
      refine (abs_sub_le _ (f (k + (m : ℤ) • unitStep j)) _).trans ?_
      push_cast
      linarith [h (k + (m : ℤ) • unitStep j), ih k]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using up m k
  · have := up m (k + (-(m : ℤ)) • unitStep j)
    rw [show k + (-(m : ℤ)) • unitStep j + (m : ℤ) • unitStep j = k by
      rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero], abs_sub_comm] at this
    simpa using this

/-- The same in both coordinates: the change is at most the distance. -/
theorem lip (f : Z2 → ℝ) (h : ∀ k j, |f (k + unitStep j) - f k| ≤ 1) (k k' : Z2) :
    |f k - f k'| ≤ M0.nl (k - k') := by
  have e : k = k' + (k 0 - k' 0) • unitStep 0 + (k 1 - k' 1) • unitStep 1 := by
    funext i
    fin_cases i <;> simp [unitStep]
  have h0 := lip_line f 0 (fun k => h k 0) k' (k 0 - k' 0)
  have h1 := lip_line f 1 (fun k => h k 1) (k' + (k 0 - k' 0) • unitStep 0) (k 1 - k' 1)
  rw [← e] at h1
  refine (abs_sub_le _ (f (k' + (k 0 - k' 0) • unitStep 0)) _).trans ?_
  refine (add_le_add h1 h0).trans (le_of_eq ?_)
  unfold M0.nl
  simp only [Pi.sub_apply]
  push_cast
  ring

theorem nl_le (ζ : ℂ) (k : Z2) : M0.nl (k - kstar ζ) ≤ 2 * ‖toC k - ζ‖ + 1 := by
  have h : ∀ (a : ℤ) (t : ℝ), |((a - round t : ℤ) : ℝ)| ≤ |(a : ℝ) - t| + 1 / 2 := by
    intro a t
    have h1 := abs_sub_le (a : ℝ) t (round t : ℝ)
    push_cast
    linarith [abs_sub_round t]
  have h0 := h (k 0) ζ.re
  have h1 := h (k 1) ζ.im
  have e0 : (k - kstar ζ) 0 = k 0 - round ζ.re := by simp [kstar]
  have e1 : (k - kstar ζ) 1 = k 1 - round ζ.im := by simp [kstar]
  have re : (toC k - ζ).re = (k 0 : ℝ) - ζ.re := by simp [toC]
  have im : (toC k - ζ).im = (k 1 : ℝ) - ζ.im := by simp [toC]
  have hre := Complex.abs_re_le_norm (toC k - ζ)
  have him := Complex.abs_im_le_norm (toC k - ζ)
  rw [re] at hre
  rw [im] at him
  unfold M0.nl
  rw [e0, e1]
  linarith

theorem abs_pdir_sub (d t t' : Fin 4) : |pdir d t - pdir d t'| ≤ 3 / 4 := by
  have h : ∀ u : Fin 4, -(3 / 4 : ℝ) ≤ pdir d u ∧ pdir d u ≤ 0 := by
    intro u
    unfold pdir
    have h3 : (((d - u : Fin 4).val : ℕ) : ℝ) ≤ 3 := by
      exact_mod_cast Nat.lt_succ_iff.1 (d - u).isLt
    have h0 : (0 : ℝ) ≤ (((d - u : Fin 4).val : ℕ) : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith
  rw [abs_le]
  constructor <;> linarith [h t, h t']

/-- One unit step moves the current by no more than one. -/
theorem abs_step_le (hk : k1_vertex) {q m : Z2} (T : TorusFields q m) (hq : q ≠ 0) (ζ : ℂ) (x k k' : Z2)
    (h : Nbr k k') (d : Fin 4) : |stepVal (T.E ζ k') x d - stepVal (T.E ζ k) x d| ≤ 1 := by
  have hC := (hk q m T hq).1 ζ x k k' h
  change (fun d => stepVal (T.E ζ k') x d - stepVal (T.E ζ k) x d) = 0 ∨
    UnitTurn (fun d => stepVal (T.E ζ k') x d - stepVal (T.E ζ k) x d) at hC
  rcases hC with h0 | ⟨d1, d2, _, h1, h2, h3⟩
  · have := congrFun h0 d
    simp only [Pi.zero_apply] at this
    rw [this, abs_zero]
    exact zero_le_one
  · dsimp only at h1 h2 h3
    by_cases e1 : d = d1
    · rw [e1, h1, abs_one]
    by_cases e2 : d = d2
    · rw [e2, h2, abs_neg, abs_one]
    rw [h3 d e1 e2, abs_zero]
    exact zero_le_one

/-- The current of the reference `k` against that of `k'`. -/
theorem abs_cur_sub (hk : k1_vertex) {q m : Z2} (T : TorusFields q m) (hq : q ≠ 0) (ζ : ℂ) (x k k' : Z2)
    (d : Fin 4) : |stepVal (T.E ζ k) x d - stepVal (T.E ζ k') x d| ≤ M0.nl (k - k') :=
  lip (fun k => stepVal (T.E ζ k) x d) (fun k j => abs_step_le hk T hq ζ x k _ ⟨j, Or.inl rfl⟩ d) k k'

/-- On a large period `q` is not zero and the correction is at most one. -/
theorem basic {one : Bool} {σ c0 : ℝ} {lam : ℂ} {q m : Z2} (happ : Approx one σ c0 lam q m) (σ0 : 0 < σ)
    (σ1 : σ ≤ 1) : q ≠ 0 ∧ ∀ d, |corr lam q m d| ≤ 1 := by
  have hq : q ≠ 0 := by
    intro h
    have h5 := happ.1
    have z : toC (0 : Z2) = 0 := by
      apply Complex.ext <;> simp [toC]
    rw [h, z, norm_zero] at h5
    linarith
  refine ⟨hq, fun d => (E1Sync.abs_corr lam hq d).trans ?_⟩
  have h5 := happ.1
  have e2 : epsOf lam q m ≤ 2 * σ ^ 3 := happ.2.2.2.1
  have e3 : σ ^ 3 ≤ 1 := pow_le_one₀ σ0.le σ1
  have n : NN q = ‖toC q‖ ^ 2 := by
    unfold NN
    rw [Complex.normSq_eq_norm_sq]
  have n5 : (25 : ℝ) ≤ NN q := by
    rw [n]
    nlinarith
  rw [div_le_one (by linarith)]
  linarith

/-- At a vertex of the system the differences of the true current and a corrected reference current are
integers with zero sum. -/
theorem int_diff (het : e1_true) (hec : e1_corr) {q m : Z2} (T : TorusFields q m) (hq : q ≠ 0) (lam θ : ℂ)
    (B : Set Z2) (X : Sys) (hX : IsSystem B lam θ X) (x : Z2) (hx : x ∈ B) (hnb : ∀ d, x + step d ∈ B) (k : Z2) :
    ∃ A : Fin 4 → ℤ, (∀ d, stepVal X.E x d - Eref T lam (zetaAt T lam θ x) x k d = A d) ∧ ∑ d, A d = 0 := by
  have ec := hec q m T hq lam θ x k k
  have int : ∀ d, ∃ n : ℤ, stepVal X.E x d - Eref T lam (zetaAt T lam θ x) x k d = n := by
    intro d
    rw [ec.1 d]
    have h0 := fun y (hy : y ∈ B) => (het q m T hq lam θ B X hX 0 y hy).1 k
    have h1 := fun y (hy : y ∈ B) => (het q m T hq lam θ B X hX 1 y hy).1 k
    have w : x - unitStep 0 ∈ B := by
      have e : x + step 2 = x - unitStep 0 := by
        funext i
        fin_cases i <;> simp [step, unitStep, sub_eq_add_neg]
      exact e ▸ hnb 2
    have s : x - unitStep 1 ∈ B := by
      have e : x + step 3 = x - unitStep 1 := by
        funext i
        fin_cases i <;> simp [step, unitStep, sub_eq_add_neg]
      exact e ▸ hnb 3
    unfold stepVal
    by_cases d0 : d = 0
    · simp only [if_pos d0]
      exact h0 x hx
    by_cases d1 : d = 1
    · simp only [if_neg d0, if_pos d1]
      exact h1 x hx
    by_cases d2 : d = 2
    · simp only [if_neg d0, if_neg d1, if_pos d2]
      obtain ⟨n, hn⟩ := h0 _ w
      exact ⟨-n, by push_cast; linarith⟩
    · simp only [if_neg d0, if_neg d1, if_neg d2]
      obtain ⟨n, hn⟩ := h1 _ s
      exact ⟨-n, by push_cast; linarith⟩
  choose A hA using int
  refine ⟨A, hA, ?_⟩
  have h : ∑ d, (A d : ℝ) = 0 := by
    simp only [← hA]
    rw [Finset.sum_sub_distrib, E1Sync.sum_stepVal, hX.solenoidal x hx hnb, ec.2.2.2.1, sub_zero]
  exact_mod_cast h

/-- The vertex lemma at a vertex of the system: the stack loss against a reference is a natural number, and a zero
loss bounds the difference of the currents. -/
theorem loss_facts (het : e1_true) (hec : e1_corr) :
    lemVertex → ∃ C : ℝ, 0 ≤ C ∧ ∀ (q m : Z2) (T : TorusFields q m) (R : RotorFields T), q ≠ 0 →
      ∀ (lam θ : ℂ) (B : Set Z2) (X : Sys), IsSystem B lam θ X → ∀ x, x ∈ B → (∀ d, x + step d ∈ B) →
      ∀ k ℓ : Z2, (∃ n : ℕ, lossS T R X lam (zetaAt T lam θ x) x k ℓ = n) ∧
        (lossS T R X lam (zetaAt T lam θ x) x k ℓ = 0 →
          ∀ d, |stepVal X.E x d - Eref T lam (zetaAt T lam θ x) x k d| ≤ C) := by
  rintro ⟨C, C0, hv⟩
  refine ⟨C, C0, fun q m T R hq lam θ B X hX x hx hnb k ℓ => ?_⟩
  obtain ⟨A, hA, hsum⟩ := int_diff het hec T hq lam θ B X hX x hx hnb k
  have key := hv (X.arrow x) (R.Ta k ℓ x) (stepVal X.E x) (Eref T lam (zetaAt T lam θ x) x k) A hA hsum
  refine ⟨key.1, fun hl d => ?_⟩
  have b := key.2.2 d
  have z : (-∑ d : Fin 4, (stepVal X.E x d - Eref T lam (zetaAt T lam θ x) x k d) *
      ((pdir d (X.arrow x) - stepVal X.E x d / 2)
        - (pdir d (R.Ta k ℓ x) - Eref T lam (zetaAt T lam θ x) x k d / 2))) = 0 := hl
  rw [z, Real.sqrt_zero, add_zero, mul_one] at b
  rwa [hA d]

/-- From one reference near the true current to all of them: the difference grows linearly. -/
theorem grow (hk : k1_vertex) {q m : Z2} (T : TorusFields q m) (hq : q ≠ 0) (ζ : ℂ) (x : Z2) (d : Fin 4)
    (E C : ℝ) (C0 : 0 ≤ C) (h1 : |E - stepVal (T.E ζ (kstar ζ)) x d| ≤ C + 1) (k : Z2) :
    |E - stepVal (T.E ζ k) x d| ≤ (C + 4) * (1 + ‖toC k - ζ‖) := by
  have h2 := (abs_cur_sub hk T hq ζ x (kstar ζ) k d).trans
    (show M0.nl (kstar ζ - k) ≤ 2 * ‖toC k - ζ‖ + 1 by
      have e : M0.nl (kstar ζ - k) = M0.nl (k - kstar ζ) := by
        unfold M0.nl
        simp only [Pi.sub_apply]
        push_cast
        rw [abs_sub_comm, abs_sub_comm (((kstar ζ) 1 : ℤ) : ℝ)]
      rw [e]
      exact nl_le ζ k)
  have t := abs_sub_le E (stepVal (T.E ζ (kstar ζ)) x d) (stepVal (T.E ζ k) x d)
  have n := mul_nonneg C0 (norm_nonneg (toC k - ζ))
  have n' := norm_nonneg (toC k - ζ)
  nlinarith

/-- A weighted mean with the weights of the references of a function that grows at most linearly in the
distance of the first label from `ζ`. -/
theorem weighted (hw : weightUpper) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ Cst σ : ℝ, 0 ≤ Cst → 0 < σ → σ ≤ 1 → Cst * σ ^ 2 ≤ 1 / 2 →
      ∀ (s : Scale) (one : Bool) (ζ : ℂ),
      HasSum (fun a : Z2 × Z2 => wt_a Cst σ s one ζ a.1 a.2) 1 ∧
      ∀ (C : ℝ) (F : Z2 × Z2 → ℝ), 0 ≤ C →
        (∀ a : Z2 × Z2, Compatible a.1 a.2 → |F a| ≤ C * (1 + ‖toC a.1 - ζ‖)) →
        ∃ t : ℝ, HasSum (fun a : Z2 × Z2 => wt_a Cst σ s one ζ a.1 a.2 * F a) t ∧ |t| ≤ C * M := by
  obtain ⟨Cw, Cw0, hw⟩ := hw
  obtain ⟨S, S0, hS⟩ := WtailSums.bound_Ref (show (0 : ℝ) < 1 / 32 by norm_num) 1
  refine ⟨Cw * S, mul_nonneg Cw0.le S0, fun Cst σ hC σ0 σ1 h2 s one ζ => ?_⟩
  obtain ⟨pos, total, _, _, _, tails⟩ := hw Cst σ hC σ0 σ1 h2 s one ζ
  refine ⟨total, fun C F C0 hF => ?_⟩
  set W : Ref → ℝ := fun a => Wtail (1 / 32) ζ (toC a.1.1) with hW
  set g : Ref → ℝ := fun a => wt_a Cst σ s one ζ a.1.1 a.1.2 * F a.1 / W a with hg
  have Wpos : ∀ a, 0 < W a := fun a => WtailSums.pos _ _ _
  have le : ∀ k ℓ, wt_a Cst σ s one ζ k ℓ ≤ Cw * Wtail (1 / 32) ζ (toC k) := by
    intro k ℓ
    have h := (tails (1 / 32) (Or.inl rfl)).1 k ℓ
    have sv : 0 ≤ sval σ s := by
      cases s
      · exact σ0.le
      · exact zero_le_one
      · norm_num [sval]
    have := mul_nonneg sv (norm_nonneg (fderiv ℝ (fun z => wt_a Cst σ s one z k ℓ) ζ))
    linarith
  have gb : ∀ a : Ref, |g a| ≤ Cw * C * (1 + ‖toC a.1.1 - ζ‖) ^ 1 := by
    intro a
    have w0 := (pos a.1.1 a.1.2).1
    simp only [hg]
    rw [abs_div, abs_mul, abs_of_nonneg w0, abs_of_pos (Wpos a), div_le_iff₀ (Wpos a), pow_one]
    refine (mul_le_mul (le a.1.1 a.1.2) (hF a.1 a.2) (abs_nonneg _) ?_).trans (le_of_eq ?_)
    · exact mul_nonneg Cw0.le (WtailSums.nonneg _ _ _)
    · simp only [hW]
      ring
  obtain ⟨sm, bd⟩ := hS ζ (Cw * C) g (mul_nonneg Cw0.le C0) gb
  have eq : (fun a : Ref => Wtail (1 / 32) ζ (toC a.1.1) * g a)
      = fun a : Ref => wt_a Cst σ s one ζ a.1.1 a.1.2 * F a.1 := by
    funext a
    simp only [hg, hW]
    rw [mul_div_cancel₀]
    exact (WtailSums.pos _ _ _).ne'
  rw [eq] at sm bd
  have supp : Function.support (fun a : Z2 × Z2 => wt_a Cst σ s one ζ a.1 a.2 * F a)
      ⊆ {a : Z2 × Z2 | Compatible a.1 a.2} := by
    intro a ha
    by_contra h
    exact ha (by simp only [(pos a.1 a.2).2 h, zero_mul])
  refine ⟨_, (hasSum_subtype_iff_of_support_subset supp).1 sm.hasSum, bd.trans (le_of_eq ?_)⟩
  ring

end K2Near

open K2Near

theorem k2_near_holds : k2_near := by
  intro hk hw het hec hv c0 Cu Cst _ hCst
  obtain ⟨C, C0, near⟩ := loss_facts het hec hv
  obtain ⟨M, Mpos, hM⟩ := weighted hw
  refine ⟨C + 2 + (C + 5) * M, min 1 (1 / (2 * Cst + 2)), lt_min one_pos (by positivity),
    fun σ σ0 σle => ⟨0, ?_⟩⟩
  intro one lam q m happ _ T R _ θ B X x hZ s _
  intro ζ
  obtain ⟨hX, hx, hnb, a0, ha0, hl0⟩ := hZ
  have σ1 : σ ≤ 1 := σle.trans (min_le_left _ _)
  have h2 : Cst * σ ^ 2 ≤ 1 / 2 := by
    have h := σle.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    have : σ ^ 2 ≤ σ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hCst]
  obtain ⟨hq, small⟩ := basic happ σ0 σ1
  have refb : ∀ a : Ref, lossS T R X lam ζ x a.1.1 a.1.2 = 0 → ∀ d,
      |stepVal X.E x d - stepVal (T.E ζ a.1.1) x d| ≤ C + 1 := by
    intro a ha d
    have h := (near q m T R hq lam θ B X hX x hx hnb a.1.1 a.1.2).2 ha d
    have e : stepVal X.E x d - stepVal (T.E ζ a.1.1) x d
        = (stepVal X.E x d - Eref T lam ζ x a.1.1 d) + corr lam q m d := by
      unfold Eref
      ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add h (small d))
  have rfb : ∀ (d : Fin 4) (t : Fin 4) (E' D : ℝ), |stepVal X.E x d - E'| ≤ D →
      |rfTrue X x d - (pdir d t - E' / 2)| ≤ 1 + D / 2 := by
    intro d t E' D h
    unfold rfTrue
    have p := abs_pdir_sub d (X.arrow x) t
    rw [abs_le] at h p ⊢
    constructor <;> linarith [h.1, h.2, p.1, p.2]
  have all : ∀ (d : Fin 4) (k : Z2), |stepVal X.E x d - stepVal (T.E ζ k) x d|
      ≤ (C + 4) * (1 + ‖toC k - ζ‖) := by
    intro d k
    exact grow hk T hq ζ x d _ C C0 (ha0 ▸ refb a0 hl0 d) k
  have big : 0 ≤ (C + 5) * M := mul_nonneg (by linarith) Mpos
  refine ⟨fun a ha d => ⟨?_, ?_⟩, fun d => ?_⟩
  · exact (refb a ha d).trans (by linarith)
  · exact (rfb d _ _ _ (refb a ha d)).trans (by linarith)
  obtain ⟨total, mn⟩ := hM Cst σ hCst σ0 σ1 h2 s one ζ
  have diff : ∀ (F : Z2 × Z2 → ℝ) (v : ℝ),
      (∀ a : Z2 × Z2, Compatible a.1 a.2 → |v - F a| ≤ (C + 5) * (1 + ‖toC a.1 - ζ‖)) →
      |v - ∑' a : Z2 × Z2, wt_a Cst σ s one ζ a.1 a.2 * F a| ≤ C + 2 + (C + 5) * M := by
    intro F v hF
    obtain ⟨t, ht, bd⟩ := mn (C + 5) (fun a => v - F a) (by linarith) hF
    have h : HasSum (fun a : Z2 × Z2 => wt_a Cst σ s one ζ a.1 a.2 * F a) (v * 1 - t) :=
      ((total.mul_left v).sub ht).congr_fun fun a => by ring
    rw [h.tsum_eq, show v - (v * 1 - t) = t by ring]
    exact bd.trans (by linarith)
  constructor
  · unfold Etil
    refine diff _ _ fun a _ => (all d a.1).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · unfold rftil
    refine diff _ _ fun a _ => ?_
    refine (rfb d _ _ _ (all d a.1)).trans ?_
    have n := mul_nonneg C0 (norm_nonneg (toC a.1 - ζ))
    have n' := norm_nonneg (toC a.1 - ζ)
    nlinarith

#print axioms k2_near_holds

end FinalRotors
