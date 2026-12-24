/-
`eq:combined` (lines 286-289), the tools: the real linear system read off the complex one, the
reward as a function of the coefficients, the passage to `p = 1`, the Laurent form of `a_f` as a
quotient of polynomials, and the sets of sites with two sites far apart.
-/
import LongRange.StageBFar
import LongRange.Tree.RealOps

open MeasureTheory ArwMonotonicity ArwDensity Polynomial

namespace ArwLongrange
namespace Forest

open StageB

namespace Combine

/-! ## The real system -/

section System

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ}

/-- `(V, a)` solves the real augmented system with data `f` and `c`. -/
def Sol (P : G → ℝ) (s r p : ℝ) (f : TState G h → ℝ) (c : ℝ) (V : TState G h → ℝ) (a : ℝ) :
    Prop :=
  (∀ t, V t - meanOp P s r p V t + a * Ffun t = f t) ∧ nu P s r p V = c

omit [DecidableEq G] in
lemma Ffun_cast (t : TState G h) : (Ffun t : ℂ) = ((Ffun t : ℝ) : ℂ) := by
  simp [Ffun, apply_ite ((↑) : ℝ → ℂ)]

/-- A bounded real solution is a complex one. -/
lemma isSol_cast {P : G → ℝ} {s r p : ℝ} {f : TState G h → ℝ} {c : ℝ} {V : TState G h → ℝ}
    {a M : ℝ} (hsol : Sol P s r p f c V a) (hV : ∀ t, |V t| ≤ M) :
    IsSol P s (r : ℂ) (p : ℂ) (fun t => (f t : ℂ)) (c : ℂ) (fun t => (V t : ℂ)) (a : ℂ) := by
  refine ⟨⟨M, fun t => ?_⟩, fun t => ?_, ?_⟩
  · rw [Complex.norm_real]; exact hV t
  · rw [meanOp_cast, Ffun_cast]
    have H := congrArg ((↑) : ℝ → ℂ) (hsol.1 t)
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] at H ⊢
    exact H
  · rw [nu_cast, hsol.2]

omit [AddCommGroup G] [DecidableEq G] in
lemma finite_states [Finite G] : Finite (TState G h) := by
  have : Finite (TCell G) := Finite.of_injective (fun c => (c.step, c.bit, c.new, c.kids))
    (by rintro ⟨⟩ ⟨⟩ e; simpa using e)
  infer_instance

/-- **The real system has one solution**, the real part of the complex one, with its bound. -/
lemma real_system (hOp : OperatorPiece) (hSys : SystemPiece) :
    ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∃ δ₀ ρ C : ℝ, 0 < δ₀ ∧ 0 < ρ ∧ 0 < C ∧
      ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Finite G] (P : G → ℝ) (δ : ℝ),
        IsStepLaw P δ → δ ≤ δ₀ → ∀ r p : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → |r - sOf lam| ≤ ρ →
          p ∈ Set.Icc (1 / 16 : ℝ) 1 → ∀ (f : TState G h → ℝ) (c B : ℝ), (∀ t, |f t| ≤ B) →
            |c| ≤ B → ∃ (V : TState G h → ℝ) (a : ℝ), Sol P (sOf lam) r p f c V a ∧
              (∀ t, |V t| ≤ C * B) ∧ |a| ≤ C * B ∧
              ∀ V' a', Sol P (sOf lam) r p f c V' a' → V' = V ∧ a' = a := by
  intro h hh lam hlam
  obtain ⟨CO, -, HO⟩ := hOp h hh
  obtain ⟨δ₁, ρ₁, CS, hδ₁, hρ₁, hCS, HS⟩ := hSys h hh lam hlam
  refine ⟨δ₁, ρ₁, 2 * CS, hδ₁, hρ₁, by positivity, ?_⟩
  intro G _ _ _ P δ hP hδ r p hr hrs hp f c B hf hc
  have := finite_states (G := G) (h := h)
  have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 := by
    unfold sOf
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have hr2 : ‖(r : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr.1]; linarith [hr.2]
  have hp2 : ‖(p : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_trans (by norm_num) hp.1)]; linarith [hp.2]
  have hnear : NearPar lam ρ₁ (r : ℂ) (p : ℂ) :=
    ⟨by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hrs,
      p, hp, by simpa using hρ₁.le⟩
  have hfC : Bdd B (fun t => (f t : ℂ)) := fun t => by rw [Complex.norm_real]; exact hf t
  obtain ⟨V, a, hS, hV, ha, huniq⟩ :=
    HS G P δ hP hδ (r : ℂ) p hnear (fun t => (f t : ℂ)) c B hfC
  have hbd : CS * (B + ‖(c : ℂ)‖) ≤ 2 * CS * B := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left hc hCS.le]
  obtain ⟨-, -, HL⟩ := HO G P δ hP (sOf lam) hs (r : ℂ) p hr2 hp2
  set Vr : TState G h → ℝ := fun t => (V t).re with hVr
  set Vi : TState G h → ℝ := fun t => (V t).im with hVi
  have hVrB : Bdd (CS * (B + ‖(c : ℂ)‖)) (fun t => (Vr t : ℂ)) := fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hV t)
  have hViB : Bdd (CS * (B + ‖(c : ℂ)‖)) (fun t => (Vi t : ℂ)) := fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans (hV t)
  have hdec : V = fun t => Complex.I * (Vi t : ℂ) + (Vr t : ℂ) := by
    funext t
    rw [add_comm, mul_comm]
    exact (Complex.re_add_im (V t)).symm
  have hlin := (HL _ _ _ hViB hVrB).2.2.2.2 Complex.I
  have hMV : ∀ t, meanOp P (sOf lam) (r : ℂ) p V t
      = Complex.I * ((meanOp P (sOf lam) r p Vi t : ℝ) : ℂ)
        + ((meanOp P (sOf lam) r p Vr t : ℝ) : ℂ) := fun t => by
    conv_lhs => rw [hdec]
    rw [hlin.1 t, meanOp_cast, meanOp_cast]
  have hνV : nu P (sOf lam) (r : ℂ) p V = Complex.I * ((nu P (sOf lam) r p Vi : ℝ) : ℂ)
      + ((nu P (sOf lam) r p Vr : ℝ) : ℂ) := by
    conv_lhs => rw [hdec]
    rw [hlin.2.1, nu_cast, nu_cast]
  have hVrS : Sol P (sOf lam) r p f c Vr a.re := by
    refine ⟨fun t => ?_, ?_⟩
    · have H := congrArg Complex.re (hS.2.1 t)
      rw [hMV, Ffun_cast] at H
      simpa [hVr] using H
    · have H := congrArg Complex.re hS.2.2
      rw [hνV] at H
      simpa using H
  refine ⟨Vr, a.re, hVrS, fun t => ((Complex.abs_re_le_norm _).trans (hV t)).trans hbd,
    ((Complex.abs_re_le_norm _).trans ha).trans hbd, fun W b hW => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ t, |W t| ≤ M := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun t => |W t|).bddAbove
    exact ⟨M, fun t => hM ⟨t, rfl⟩⟩
  obtain ⟨h1, h2⟩ := huniq _ _ (isSol_cast hW hM)
  refine ⟨funext fun t => ?_, ?_⟩
  · simp [hVr, ← congrFun h1 t]
  · rw [← h2, Complex.ofReal_re]

/-- The bound for the system is the uniqueness of its solution. -/
lemma linearOK_of {G : Type} [AddCommGroup G] [DecidableEq G] {P : G → ℝ} {s r p C : ℝ} {H : ℕ}
    (hsys : ∀ (f : TState G H → ℝ) (c B : ℝ), (∀ t, |f t| ≤ B) → |c| ≤ B →
      ∃ (V : TState G H → ℝ) (a : ℝ), Sol P s r p f c V a ∧ (∀ t, |V t| ≤ C * B) ∧
        |a| ≤ C * B ∧ ∀ V' a', Sol P s r p f c V' a' → V' = V ∧ a' = a) :
    LinearOK P s r p H C := by
  intro V a δ h1 h2
  obtain ⟨V', a', -, hV, ha, huniq⟩ :=
    hsys (fun t => V t - meanOp P s r p V t + a * Ffun t) (nu P s r p V) δ h1 h2
  obtain ⟨e1, e2⟩ := huniq V a ⟨fun _ => rfl, rfl⟩
  subst e1 e2
  exact ⟨hV, ha⟩

end System

/-! ## The coefficients and the reward -/

section Coeff

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- The coefficient of `p ^ i` in `c_A`. -/
def coefAt (γ : Finset G → ℕ → ℕ → ℝ) (deg : ℕ) (r : ℝ) (i : ℕ) (A : Finset G) : ℝ :=
  ∑ j ∈ Finset.range (deg + 1), γ A i j * r ^ j

lemma polyTwo_eq (a : ℕ → ℕ → ℝ) (deg : ℕ) (p r : ℝ) : polyTwo a deg p r
    = ∑ i ∈ Finset.range (deg + 1), (∑ j ∈ Finset.range (deg + 1), a i j * r ^ j) * p ^ i := by
  unfold polyTwo
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma continuous_polyTwo (a : ℕ → ℕ → ℝ) (deg : ℕ) (r : ℝ) :
    Continuous fun p => polyTwo a deg p r := by
  unfold polyTwo
  fun_prop

omit [AddCommGroup G] in
lemma abs_coefAt_le {γ : Finset G → ℕ → ℕ → ℝ} {deg : ℕ} {r B : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ v : G, ∑ A ∈ Finset.univ.filter (fun A => v ∈ A),
      ∑ i ∈ Finset.range (deg + 1), ∑ j ∈ Finset.range (deg + 1), |γ A i j| ≤ B)
    {A : Finset G} (hA : A.Nonempty) {i : ℕ} (hi : i ∈ Finset.range (deg + 1)) :
    |coefAt γ deg r i A| ≤ B := by
  obtain ⟨v, hv⟩ := hA
  refine le_trans ?_ (hB v)
  refine le_trans ?_ (Finset.single_le_sum (fun A _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => abs_nonneg (γ A i j))
    (Finset.mem_filter.2 ⟨Finset.mem_univ A, hv⟩))
  refine le_trans ?_ (Finset.single_le_sum (fun i _ =>
    Finset.sum_nonneg fun j _ => abs_nonneg (γ A i j)) hi)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg hr.1 j)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hr.1 hr.2)

lemma abs_reward_le {H L : ℕ} {c : Finset G → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ A : Finset G, 2 ≤ A.card → |c A| ≤ M) (t : TState G H) :
    |reward c L t| ≤ 2 ^ (2 ^ H) * M := by
  have _ := ‹Fintype G›
  unfold reward
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ M fun B _ => ?_).trans ?_
  · split_ifs with hB
    · refine hc _ ?_
      rw [Finset.card_image_of_injOn fun i hi j hj e => hB.2.2.2 i hi j hj e]
      exact hB.1
    · simpa using hM
  · rw [nsmul_eq_mul, Finset.card_powerset]
    refine mul_le_mul_of_nonneg_right ?_ hM
    exact_mod_cast Nat.pow_le_pow_right (by norm_num)
      ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)

omit [Fintype G] in
lemma reward_sum {H L n : ℕ} (c : ℕ → Finset G → ℝ) (u : ℕ → ℝ) (t : TState G H) :
    reward (fun A => ∑ i ∈ Finset.range n, c i A * u i) L t
      = ∑ i ∈ Finset.range n, reward (c i) L t * u i := by
  unfold reward
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  split_ifs <;> simp

end Coeff

/-! ## Up to `p = 1`, and the quotient of polynomials -/

lemma le_of_Ico {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ p ∈ Set.Ico (1 / 16 : ℝ) 1, f p ≤ g p) :
    ∀ p ∈ Set.Icc (1 / 16 : ℝ) 1, f p ≤ g p := by
  intro p hp
  rw [← closure_Ico (by norm_num : (1 / 16 : ℝ) ≠ 1)] at hp
  exact le_on_closure h hf.continuousOn hg.continuousOn hp

lemma laurent_poly (N deg : ℕ) (u : ℕ → ℝ) (b : ℤ → ℝ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ 2 * N + deg ∧ ∀ p : ℝ, p ≠ 0 →
      Q.eval p / p ^ N = (∑ i ∈ Finset.range (deg + 1), u i * p ^ i)
        + ∑ k ∈ Finset.Icc (-(N : ℤ)) N, b k * p ^ k := by
  refine ⟨(∑ i ∈ Finset.range (deg + 1), C (u i) * X ^ (i + N))
    + ∑ k ∈ Finset.Icc (-(N : ℤ)) N, C (b k) * X ^ (k + N).toNat, ?_, fun p hp => ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_) <;>
      refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_X_pow_le _ _).trans ?_
    · have := Finset.mem_range.1 hi; omega
    · have := Finset.mem_Icc.1 hi; omega
  · rw [div_eq_iff (pow_ne_zero _ hp), eval_add, eval_finsetSum, eval_finsetSum, add_mul,
      Finset.sum_mul, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by simp [pow_add, mul_assoc]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : 0 ≤ k + N := by have := (Finset.mem_Icc.1 hk).1; omega
      rw [eval_mul, eval_C, eval_pow, eval_X, mul_assoc]
      congr 1
      rw [← zpow_natCast, Int.toNat_of_nonneg hk', zpow_add₀ hp, zpow_natCast]

/-- A real number close to a complex Laurent polynomial is close to its real part. -/
lemma abs_sub_re_le {a p E : ℝ} (s : Finset ℤ) (ak : ℤ → ℂ)
    (h : ‖(a : ℂ) - ∑ k ∈ s, ak k * (p : ℂ) ^ k‖ ≤ E) :
    |a - ∑ k ∈ s, (ak k).re * p ^ k| ≤ E := by
  have e : a - ∑ k ∈ s, (ak k).re * p ^ k = ((a : ℂ) - ∑ k ∈ s, ak k * (p : ℂ) ^ k).re := by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.ofReal_zpow, Complex.re_mul_ofReal]
  rw [e]
  exact (Complex.abs_re_le_norm _).trans h

/-! ## The sets with two sites far apart -/

/-- The sum of `c` over the sets with two related sites is `b` times the sum of `K` over the related
pairs, up to the sum of the errors over the related pairs. -/
lemma far_sets_le {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] (U : Finset G)
    (W : G → G → Prop) [DecidableRel W] (hW : ∀ x y, W x y → x ≠ y) (c : Finset G → ℝ) (b : ℝ)
    (K E : G → ℝ) (hK : ∀ z, K (-z) = K z) (hsym : ∀ x y, W x y → W y x)
    (hE : ∀ v w, v ≠ w → ∑ A ∈ Finset.univ.filter (fun A => v ∈ A ∧ w ∈ A),
      |c A - (if A = {v, w} then 2 * b * K (v - w) else 0)| ≤ E (v - w))
    [DecidablePred fun A : Finset G => ∃ x ∈ A, ∃ y ∈ A, W x y] :
    |(∑ A ∈ U.powerset, if ∃ x ∈ A, ∃ y ∈ A, W x y then c A else 0)
        - b * ∑ x ∈ U, ∑ y ∈ U, if W x y then K (x - y) else 0|
      ≤ ∑ x ∈ U, ∑ y ∈ U, if W x y then E (x - y) else 0 := by
  set m : Finset G → ℝ := fun A =>
    ∑ x ∈ U, ∑ y ∈ U, if W x y ∧ A = {x, y} then b * K (x - y) else 0 with hm
  set e : Finset G → G → G → ℝ := fun A x y =>
    |c A - (if A = {x, y} then 2 * b * K (x - y) else 0)| with he
  have hsum : ∑ A ∈ U.powerset, m A = b * ∑ x ∈ U, ∑ y ∈ U, if W x y then K (x - y) else 0 := by
    simp only [hm, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    by_cases h : W x y
    · have : ({x, y} : Finset G) ∈ U.powerset := by
        simp [Finset.insert_subset_iff, hx, hy]
      simp only [h, true_and, ite_true]
      rw [Finset.sum_ite_eq', ite_eq_left this]
    · simp [h]
  have hA : ∀ A ∈ U.powerset, |(if ∃ x ∈ A, ∃ y ∈ A, W x y then c A else 0) - m A|
      ≤ ∑ x ∈ U, ∑ y ∈ U, if W x y ∧ x ∈ A ∧ y ∈ A then e A x y else 0 := by
    intro A hAU
    have h0 : ∀ x y, 0 ≤ if W x y ∧ x ∈ A ∧ y ∈ A then e A x y else 0 := fun x y => by
      split_ifs
      exacts [abs_nonneg _, le_rfl]
    split_ifs with hfar
    · obtain ⟨x0, hx0, y0, hy0, hw⟩ := hfar
      have hxU := Finset.mem_powerset.1 hAU hx0
      have hyU := Finset.mem_powerset.1 hAU hy0
      have hne := hW _ _ hw
      have hpair : ∀ x y : G, x ≠ y →
          (({x0, y0} : Finset G) = {x, y} ↔ x = x0 ∧ y = y0 ∨ x = y0 ∧ y = x0) := by
        intro x y _
        rw [← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair, Set.pair_eq_pair_iff]
        constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h2.symm, h1.symm⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h2.symm, h1.symm⟩
      have hmA : m A = if A = {x0, y0} then 2 * b * K (x0 - y0) else 0 := by
        split_ifs with h2
        · have : ∀ x y : G, (if W x y ∧ A = {x, y} then b * K (x - y) else 0)
              = (if x = x0 then if y = y0 then b * K (x0 - y0) else 0 else 0)
                + (if x = y0 then if y = x0 then b * K (x0 - y0) else 0 else 0) := by
            intro x y
            by_cases h1 : x = x0 ∧ y = y0
            · obtain ⟨rfl, rfl⟩ := h1
              simp [hw, h2, hne]
            by_cases h3 : x = y0 ∧ y = x0
            · obtain ⟨rfl, rfl⟩ := h3
              have : b * K (x - y) = b * K (y - x) := by rw [← hK, neg_sub]
              simp [hsym _ _ hw, h2, hne.symm, Finset.pair_comm y x, this]
            have : ¬ (W x y ∧ A = {x, y}) := fun ⟨hw', h4⟩ => by
              rcases (hpair x y (hW _ _ hw')).1 (h2.symm.trans h4) with h | h
              exacts [h1 h, h3 h]
            rw [ite_eq_right this]
            rw [← ite_and, ← ite_and, ite_eq_right h1, ite_eq_right h3, add_zero]
          simp only [hm, this, Finset.sum_add_distrib, Finset.sum_ite_irrel,
            Finset.sum_const_zero, Finset.sum_ite_eq', ite_eq_left hxU, ite_eq_left hyU]
          ring
        · refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ite_eq_right ?_
          rintro ⟨hw', h4⟩
          have hx : x0 = x ∨ x0 = y := by simpa [h4] using hx0
          have hy : y0 = x ∨ y0 = y := by simpa [h4] using hy0
          refine h2 (h4.trans ?_)
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          exacts [absurd rfl hne, rfl, Finset.pair_comm _ _, absurd rfl hne]
      rw [hmA]
      refine le_trans ?_ (Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ => h0 x y) hxU)
      refine le_trans ?_ (Finset.single_le_sum (fun y _ => h0 x0 y) hyU)
      rw [ite_eq_left (show W x0 y0 ∧ x0 ∈ A ∧ y0 ∈ A from ⟨hw, hx0, hy0⟩)]
    · have : m A = 0 := Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ite_eq_right <| by
        rintro ⟨hw, h4⟩
        exact hfar ⟨x, by simp [h4], y, by simp [h4], hw⟩
      rw [this, sub_zero, abs_zero]
      exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => h0 x y
  rw [← hsum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hA).trans ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : W x y
  · rw [ite_eq_left h]
    refine le_trans ?_ (hE x y (hW _ _ h))
    simp only [h, true_and]
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun A hA => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hA).2⟩)
      fun _ _ _ => abs_nonneg _
  · simp [h]

end Combine

end Forest
end ArwLongrange
