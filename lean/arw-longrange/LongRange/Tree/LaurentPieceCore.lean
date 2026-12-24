/-
Lines 117-123, the second part of `l:linear`: for data polynomial in `p` the solution of the linear
system is within `(C δ) ^ j` of Laurent polynomials in `p` of bounded degrees. The rank estimates
give one approximate inverse, with `b ^ (-h)` for `1 / ν W` and the finite sum of `M ^ k`, `k < h`,
for the Neumann series; `j` rounds on the residual and the bound of `SystemPiece` finish.
-/
import LongRange.StageBTree

namespace ArwLongrange
namespace StageB
namespace Laurent

/-! ## Laurent polynomials with values in a module -/

variable {U : Type*} {z : U → ℂ} {E E' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup E']
  [Module ℂ E'] {N N' D : ℕ}

/-- The Laurent polynomials in `z p` with exponents in `[-N, N]`. -/
def Laur (z : U → ℂ) (N : ℕ) : Submodule ℂ (U → E) :=
  Submodule.span ℂ {Φ | ∃ k : ℤ, k.natAbs ≤ N ∧ ∃ φ : E, Φ = fun p => z p ^ k • φ}

lemma laur_gen {k : ℤ} (hk : k.natAbs ≤ N) (φ : E) : (fun p => z p ^ k • φ) ∈ Laur z N :=
  Submodule.subset_span ⟨k, hk, φ, rfl⟩

lemma laur_mono (h : N ≤ N') {Φ : U → E} (hΦ : Φ ∈ Laur z N) : Φ ∈ Laur z N' :=
  Submodule.span_mono (by
    rintro _ ⟨k, hk, φ, e⟩
    exact ⟨k, hk.trans h, φ, e⟩) hΦ

lemma laur_const (φ : E) : (fun _ => φ) ∈ Laur z N := by
  have := laur_gen (z := z) (N := N) (k := 0) (by simp) φ
  simpa using this

/-- An operator which is a Laurent polynomial of degree `D` raises the degree by `D`. -/
lemma laur_op (hz : ∀ p, z p ≠ 0) (T : U → E →ₗ[ℂ] E')
    (hT : ∀ φ, (fun p => T p φ) ∈ Laur z D) {Φ : U → E} (hΦ : Φ ∈ Laur z N) :
    (fun p => T p (Φ p)) ∈ Laur z (N + D) := by
  induction hΦ using Submodule.span_induction with
  | mem Φ hm =>
    obtain ⟨k, hk, φ, rfl⟩ := hm
    have shift : ∀ Ψ : U → E', Ψ ∈ Laur z D → (fun p => z p ^ k • Ψ p) ∈ Laur z (N + D) := by
      intro Ψ hΨ
      induction hΨ using Submodule.span_induction with
      | mem Ψ hm =>
        obtain ⟨m, hm, ψ, rfl⟩ := hm
        have e : (fun p => z p ^ k • z p ^ m • ψ) = fun p => z p ^ (k + m) • ψ :=
          funext fun p => by rw [smul_smul, zpow_add₀ (hz p)]
        rw [e]
        exact laur_gen (by omega) ψ
      | zero => simp only [Pi.zero_apply, smul_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => simp only [Pi.add_apply, smul_add]; exact Submodule.add_mem _ ha hb
      | smul c a _ ha =>
        simp only [Pi.smul_apply, smul_comm _ c]
        exact Submodule.smul_mem _ c ha
    simp only [map_smul]
    exact shift _ (hT φ)
  | zero => simp only [Pi.zero_apply, map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => simp only [Pi.add_apply, map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    simp only [Pi.smul_apply, map_smul]
    exact Submodule.smul_mem _ c ha

lemma laur_map (hz : ∀ p, z p ≠ 0) (L : E →ₗ[ℂ] E') {Φ : U → E} (hΦ : Φ ∈ Laur z N) :
    (fun p => L (Φ p)) ∈ Laur z N :=
  laur_op (D := 0) hz (fun _ => L) (fun φ => laur_const (L φ)) hΦ

lemma laur_zpow (hz : ∀ p, z p ≠ 0) (m : ℤ) {Φ : U → E} (hΦ : Φ ∈ Laur z N) :
    (fun p => z p ^ m • Φ p) ∈ Laur z (N + m.natAbs) :=
  laur_op hz (fun p => z p ^ m • LinearMap.id) (fun φ => laur_gen le_rfl φ) hΦ

/-- The coefficients of a Laurent polynomial. -/
lemma laur_coeffs {Φ : U → E} (hΦ : Φ ∈ Laur z N) :
    ∃ φ : ℤ → E, ∀ p, Φ p = ∑ k ∈ Finset.Icc (-(N : ℤ)) N, z p ^ k • φ k := by
  induction hΦ using Submodule.span_induction with
  | mem Φ hm =>
    obtain ⟨k, hk, φ, rfl⟩ := hm
    refine ⟨Pi.single k φ, fun p => ?_⟩
    rw [Finset.sum_eq_single k]
    · rw [Pi.single_eq_same]
    · intro m _ hm
      rw [Pi.single_eq_of_ne hm, smul_zero]
    · intro h
      exact absurd (Finset.mem_Icc.2 (by omega)) h
  | zero => exact ⟨0, fun p => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨φ, hφ⟩ := ha
    obtain ⟨ψ, hψ⟩ := hb
    exact ⟨φ + ψ, fun p => by
      simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hφ, hψ]⟩
  | smul c a _ ha =>
    obtain ⟨φ, hφ⟩ := ha
    exact ⟨c • φ, fun p => by
      simp only [Pi.smul_apply, hφ, Finset.smul_sum, smul_comm c]⟩

/-! ## Bounded functions of states -/

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ}

/-- The bounded functions on states. -/
def Bd (G : Type) [AddCommGroup G] (h : ℕ) : Submodule ℂ (TState G h → ℂ) where
  carrier := {f | ∃ B, Bdd B f}
  add_mem' := fun ⟨A, ha⟩ ⟨B, hb⟩ =>
    ⟨A + B, fun t => (norm_add_le _ _).trans (add_le_add (ha t) (hb t))⟩
  zero_mem' := ⟨0, fun t => by simp⟩
  smul_mem' := fun c _ ⟨A, ha⟩ => ⟨‖c‖ * A, fun t => by
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (ha t) (norm_nonneg c)⟩

omit [DecidableEq G] in
lemma frontier_le (t : TState G h) : ‖(Wfun t : ℂ)‖ ≤ 2 ^ h * 2 := by
  have : frontier t ≤ 2 ^ h * 2 := by
    refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => ?_).trans ?_
    · split_ifs
      · exact Nat.le_of_lt_succ (t.tree i).kids.isLt
      · exact Nat.zero_le _
    · rw [Nat.card_Ico, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  rw [Wfun, Complex.norm_natCast]
  exact_mod_cast this

/-- `W`, `F` and multiplication by `W`. -/
noncomputable def Wb : Bd G h := ⟨Wfun, _, frontier_le⟩

omit [DecidableEq G] in
lemma norm_Ffun_le (t : TState G h) : ‖(Ffun t : ℂ)‖ ≤ 1 := by
  unfold Ffun
  split_ifs <;> simp

noncomputable def Fb : Bd G h := ⟨Ffun, 1, norm_Ffun_le⟩

/-! ## One approximate inverse, at one value of the parameters -/

omit [AddCommGroup G] [DecidableEq G] in
lemma bdd_add {f g : TState G h → ℂ} {A B : ℝ} (hf : Bdd A f) (hg : Bdd B g) :
    Bdd (A + B) (f + g) := fun t => (norm_add_le _ _).trans (add_le_add (hf t) (hg t))

omit [AddCommGroup G] [DecidableEq G] in
lemma bdd_sub {f g : TState G h → ℂ} {A B : ℝ} (hf : Bdd A f) (hg : Bdd B g) :
    Bdd (A + B) (f - g) := fun t => (norm_sub_le _ _).trans (add_le_add (hf t) (hg t))

omit [AddCommGroup G] [DecidableEq G] in
lemma bdd_smul {f : TState G h → ℂ} {c : ℂ} {A B : ℝ} (hc : ‖c‖ ≤ A) (hf : Bdd B f) :
    Bdd (A * B) (c • f) := fun t => by
  rw [Pi.smul_apply, norm_smul]
  exact mul_le_mul hc (hf t) (norm_nonneg _) ((norm_nonneg _).trans hc)

omit [AddCommGroup G] [DecidableEq G] in
lemma bdd_mono {f : TState G h → ℂ} {A B : ℝ} (hf : Bdd A f) (h : A ≤ B) : Bdd B f :=
  fun t => (hf t).trans h

omit [DecidableEq G] in
lemma bdd_pow {M : Bd G h →ₗ[ℂ] Bd G h} {CO A : ℝ}
    (hM : ∀ (f : Bd G h) (B : ℝ), Bdd B f.1 → Bdd (CO * B) (M f).1)
    (f : Bd G h) (hf : Bdd A f.1) (k : ℕ) : Bdd (CO ^ k * A) ((M ^ k) f).1 := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have := hM _ _ ih
    rw [← Module.End.mul_apply, ← pow_succ', ← mul_assoc, ← pow_succ'] at this
    exact this

section Algebra

variable {X : Type*} [AddCommGroup X] [Module ℂ X] (M : X →ₗ[ℂ] X)

/-- The finite Neumann sum. -/
lemma telescope (w : X) (n : ℕ) : ∑ k ∈ Finset.range n, (M ^ k) w
    - M (∑ k ∈ Finset.range n, (M ^ k) w) = w - (M ^ n) w := by
  rw [map_sum, ← Finset.sum_sub_distrib]
  simpa only [← Module.End.mul_apply, ← pow_succ', pow_zero, Module.End.one_apply] using
    Finset.sum_range_sub' (fun k => (M ^ k) w) n

lemma approx_sol {F W g w : X} {q a b : ℂ} {n : ℕ} (hw : w = g - a • F - ((1 - b) * q) • W) :
    (q • W + ∑ k ∈ Finset.range n, (M ^ k) w)
      - M (q • W + ∑ k ∈ Finset.range n, (M ^ k) w) + a • F
      = g - (q • (M W - b • W) + (M ^ n) w) := by
  have t := telescope M w n
  rw [sub_eq_iff_eq_add] at t
  rw [map_add, map_smul]
  generalize M (∑ k ∈ Finset.range n, (M ^ k) w) = y at t ⊢
  generalize (M ^ n) w = z at t ⊢
  rw [t, hw]
  module

lemma sub_sol {F g g' V V' : X} {a a' : ℂ} (h1 : V - M V + a • F = g)
    (h2 : V' - M V' + a' • F = g - g') : (V - V') - M (V - V') + (a - a') • F = g' := by
  rw [← sub_sub_cancel g g', ← h2, ← h1, map_sub]
  module

end Algebra

omit [DecidableEq G] in
/-- The residuals of the approximate solution of `(1 - M) V + a F = g`, `ν V = e`. -/
lemma residual {M : Bd G h →ₗ[ℂ] Bd G h} {ν : Bd G h →ₗ[ℂ] ℂ} {b β : ℂ} {δ E CO CR Bh : ℝ}
    (hCO : 1 ≤ CO) (hCR : 0 ≤ CR) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hBh : ‖β ^ h‖ ≤ Bh)
    (hbβ : b ^ h * β ^ h = 1) (hb : ‖b‖ ≤ 2) (hb1 : ‖1 - b‖ ≤ 3)
    (hM : ∀ (f : Bd G h) (B : ℝ), Bdd B f.1 → Bdd (CO * B) (M f).1)
    (hν : ∀ (f : Bd G h) (B : ℝ), Bdd B f.1 → ‖ν f‖ ≤ CO * B) (hνF : ν Fb = 1)
    (hMh : ∀ (f : Bd G h) (B : ℝ), Bdd B f.1 → ∀ t,
      ‖((M ^ h) f).1 t - Wfun t * ν f‖ ≤ CR * δ * B)
    (hνM : ∀ (f : Bd G h) (B : ℝ), Bdd B f.1 → ‖ν (M f) - b * ν f‖ ≤ CR * δ * B)
    (hMW : Bdd (CR * δ) (M Wb - b • (Wb : Bd G h)).1) (hνW : ‖ν Wb - b ^ h‖ ≤ CR * δ)
    (g : Bd G h) (e : ℂ) (hg : Bdd E g.1) (he : ‖e‖ ≤ E) {a : ℂ} (ha : a = ν g - (1 - b) * e)
    {w V : Bd G h} (hw : w = g - a • Fb - ((1 - b) * (β ^ h * e)) • Wb)
    (hV : V = (β ^ h * e) • Wb + ∑ k ∈ Finset.range h, (M ^ k) w) :
    let Ww : ℝ := 2 ^ h * 2
    let Kw : ℝ := 1 + (CO + 3) + 3 * Bh * Ww
    let Km : ℝ := CO ^ h * Kw
    let Kn : ℝ := 3 * Bh * CR
    let K : ℝ := (Bh * CR + CR * Kw + Ww * Kn) + (Bh * CR + h * (2 ^ h * (Kn + h * CR * Km)))
    Bdd (K * δ * E) (g - (V - M V + a • Fb)).1 ∧ ‖e - ν V‖ ≤ K * δ * E := by
  intro Ww Kw Km Kn K
  have hBh0 : 0 ≤ Bh := (norm_nonneg _).trans hBh
  have hCO0 : 0 ≤ CO := zero_le_one.trans hCO
  have hWw : 0 ≤ Ww := by positivity
  have hKw : 0 ≤ Kw := by positivity
  have hKm : 0 ≤ Km := by positivity
  have hKn : 0 ≤ Kn := by positivity
  have hW : Bdd Ww (Wb : Bd G h).1 := frontier_le
  have ha' : ‖a‖ ≤ (CO + 3) * E := by
    rw [ha, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hν g E hg)
      (by rw [norm_mul]; exact mul_le_mul hb1 he (norm_nonneg _) (by norm_num)))
  have hβe : ‖β ^ h * e‖ ≤ Bh * E := by
    rw [norm_mul]
    exact mul_le_mul hBh he (norm_nonneg _) hBh0
  have hwb : Bdd (Kw * E) w.1 := by
    have h1 : ‖(1 - b) * (β ^ h * e)‖ ≤ 3 * (Bh * E) := by
      rw [norm_mul]
      exact mul_le_mul hb1 hβe (norm_nonneg _) (by norm_num)
    rw [hw]
    refine bdd_mono (bdd_sub (bdd_sub hg (bdd_smul ha' (show Bdd 1 (Fb : Bd G h).1 from
      norm_Ffun_le))) (bdd_smul h1 hW)) (le_of_eq ?_)
    simp only [Kw]
    ring
  have hpow : ∀ k ≤ h, Bdd (Km * E) ((M ^ k) w).1 := by
    have := bdd_pow hM w hwb
    intro k hk
    refine bdd_mono (this k) ?_
    rw [show Km * E = CO ^ h * (Kw * E) by simp only [Km]; ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hCO hk) (mul_nonneg hKw hE)
  have hνWβ : ‖1 - β ^ h * ν Wb‖ ≤ Bh * (CR * δ) := by
    rw [show 1 - β ^ h * ν Wb = -(β ^ h * (ν Wb - b ^ h)) by
      rw [← hbβ]; ring, norm_neg, norm_mul]
    exact mul_le_mul hBh hνW (norm_nonneg _) hBh0
  have hνw : ‖ν w‖ ≤ Kn * δ * E := by
    have : ν w = (1 - b) * (e * (1 - β ^ h * ν Wb)) := by
      rw [hw, map_sub, map_sub, map_smul, map_smul, hνF, ha, smul_eq_mul, smul_eq_mul]
      ring
    rw [this, norm_mul, norm_mul]
    refine (mul_le_mul hb1 (mul_le_mul he hνWβ (norm_nonneg _) hE)
      (by positivity) (by norm_num)).trans_eq ?_
    simp only [Kn]
    ring
  have hsum : V - M V + a • Fb = g - ((β ^ h * e) • (M Wb - b • Wb) + (M ^ h) w) := by
    rw [hV]
    exact approx_sol M hw
  refine ⟨?_, ?_⟩
  · rw [hsum, sub_sub_cancel]
    have h1 := bdd_smul hβe hMW
    have h2 : Bdd (CR * δ * (Kw * E) + Ww * (Kn * δ * E)) ((M ^ h) w).1 := fun t => by
      have := hMh w _ hwb t
      refine (norm_le_norm_sub_add _ (Wfun t * ν w)).trans (add_le_add this ?_)
      rw [norm_mul]
      exact mul_le_mul (frontier_le t) hνw (norm_nonneg _) hWw
    refine bdd_mono (bdd_add h1 h2) ?_
    have : 0 ≤ (Bh * CR + h * (2 ^ h * (Kn + h * CR * Km))) * δ * E := by positivity
    refine (le_add_of_nonneg_right this).trans_eq ?_
    simp only [K]
    ring
  · have hνk : ∀ k ≤ h, ‖ν ((M ^ k) w)‖ ≤ 2 ^ k * (Kn + k * CR * Km) * δ * E := by
      intro k
      induction k with
      | zero => intro _; simpa using hνw
      | succ k ih =>
        intro hk
        have hk' : k ≤ h := (Nat.le_succ k).trans hk
        have h1 := hνM _ _ (hpow k hk')
        rw [pow_succ', Module.End.mul_apply]
        refine (norm_le_norm_sub_add _ (b * ν ((M ^ k) w))).trans ?_
        rw [norm_mul]
        refine (add_le_add h1 (mul_le_mul hb (ih hk') (norm_nonneg _) (by norm_num))).trans ?_
        have h2 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
        have h3 : 0 ≤ CR * Km * δ * E := by positivity
        have h4 := mul_le_mul_of_nonneg_right h2 h3
        push_cast
        rw [pow_succ] at h4 ⊢
        nlinarith
    have e1 : e - ν V = e * (1 - β ^ h * ν Wb) - ∑ k ∈ Finset.range h, ν ((M ^ k) w) := by
      rw [hV, map_add, map_smul, map_sum, smul_eq_mul]
      ring
    have h1 : ‖e * (1 - β ^ h * ν Wb)‖ ≤ E * (Bh * (CR * δ)) := by
      rw [norm_mul]
      exact mul_le_mul he hνWβ (norm_nonneg _) hE
    have h2 : ‖∑ k ∈ Finset.range h, ν ((M ^ k) w)‖
        ≤ h * (2 ^ h * (Kn + h * CR * Km) * δ * E) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
        (2 ^ h * (Kn + h * CR * Km) * δ * E) fun k hk => ?_).trans_eq (by
          rw [Finset.card_range, nsmul_eq_mul]))
      have hk' := (Finset.mem_range.1 hk).le
      refine (hνk k hk').trans ?_
      gcongr
      norm_num
    rw [e1]
    refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have : 0 ≤ (Bh * CR + CR * Kw + Ww * Kn) * δ * E := by positivity
    refine (le_add_of_nonneg_left this).trans_eq ?_
    simp only [K]
    ring

/-- `M` and `ν` as linear maps on the bounded functions. -/
lemma exists_ops {P : G → ℝ} {s : ℝ} {r p : ℂ} {C : ℝ}
    (hO : ∀ (f g : TState G h → ℂ) (B : ℝ), Bdd B f → Bdd B g →
      (∀ t, ‖meanOp P s r p f t‖ ≤ C * B) ∧ ‖nu P s r p f‖ ≤ C * B ∧
      ∀ c : ℂ, (∀ t, meanOp P s r p (fun x => c * f x + g x) t
          = c * meanOp P s r p f t + meanOp P s r p g t) ∧
        nu P s r p (fun x => c * f x + g x) = c * nu P s r p f + nu P s r p g) :
    ∃ (M : Bd G h →ₗ[ℂ] Bd G h) (ν : Bd G h →ₗ[ℂ] ℂ),
      (∀ f, (M f).1 = meanOp P s r p f.1) ∧ (∀ f, ν f = nu P s r p f.1) := by
  have lin : ∀ (c : ℂ) (f g : Bd G h),
      (∀ t, meanOp P s r p (fun x => c * f.1 x + g.1 x) t
          = c * meanOp P s r p f.1 t + meanOp P s r p g.1 t) ∧
        nu P s r p (fun x => c * f.1 x + g.1 x) = c * nu P s r p f.1 + nu P s r p g.1 := by
    rintro c ⟨f, A, hf⟩ ⟨g, B, hg⟩
    exact (hO f g (max A B) (bdd_mono hf (le_max_left _ _))
      (bdd_mono hg (le_max_right _ _))).2.2 c
  have bd : ∀ f : Bd G h, meanOp P s r p f.1 ∈ Bd G h := fun ⟨f, A, hf⟩ =>
    ⟨C * A, (hO f f A hf hf).1⟩
  have madd : ∀ f g : Bd G h, meanOp P s r p (f.1 + g.1)
      = meanOp P s r p f.1 + meanOp P s r p g.1 := fun f g => by
    funext t
    simpa only [one_mul, Pi.add_def] using (lin 1 f g).1 t
  have nadd : ∀ f g : Bd G h, nu P s r p (f.1 + g.1) = nu P s r p f.1 + nu P s r p g.1 :=
    fun f g => by simpa only [one_mul, Pi.add_def] using (lin 1 f g).2
  have m0 : meanOp P s r p (0 : TState G h → ℂ) = 0 := by
    have := madd 0 0
    simpa using this
  have n0 : nu P s r p (0 : TState G h → ℂ) = 0 := by
    have := nadd 0 0
    simpa using this
  have msmul : ∀ (c : ℂ) (f : Bd G h), meanOp P s r p (c • f.1) = c • meanOp P s r p f.1 :=
    fun c f => by
      funext t
      have := (lin c f 0).1 t
      simp only [ZeroMemClass.coe_zero, m0, Pi.zero_apply, add_zero] at this
      exact this
  have nsmul : ∀ (c : ℂ) (f : Bd G h), nu P s r p (c • f.1) = c * nu P s r p f.1 := fun c f => by
    have := (lin c f 0).2
    simp only [ZeroMemClass.coe_zero, n0, Pi.zero_apply, add_zero] at this
    exact this
  exact ⟨{ toFun := fun f => ⟨_, bd f⟩
           map_add' := fun f g => Subtype.ext (madd f g)
           map_smul' := fun c f => Subtype.ext (msmul c f) },
    { toFun := fun f => nu P s r p f.1, map_add' := nadd, map_smul' := nsmul },
    fun _ => rfl, fun _ => rfl⟩

end Laurent

open Laurent

/-- `LaurentPiece` from the rank estimates, the polynomial and operator pieces and the solvability
of the linear system. -/
theorem Laurent_of (hR : RankPiece) (hPo : PolynomialPiece) (hO : OperatorPiece)
    (hS : SystemPiece) : LaurentPiece := by
  intro h hh lam hlam D
  obtain ⟨δR, ρR, CR, hδR, hρR, hCR, rank⟩ := hR h hh lam hlam
  obtain ⟨DP, CP, -, poly⟩ := hPo h hh
  obtain ⟨CO, -, op⟩ := hO h hh
  obtain ⟨δS, ρS, CS, hδS, hρS, hCS, sys⟩ := hS h hh lam hlam
  set CO' : ℝ := max 1 CO with hCO'
  set Ww : ℝ := 2 ^ h * 2 with hWw
  set Bh : ℝ := 34 ^ h with hBh
  set Kw : ℝ := 1 + (CO' + 3) + 3 * Bh * Ww with hKw
  set Km : ℝ := CO' ^ h * Kw with hKm
  set Kn : ℝ := 3 * Bh * CR with hKn
  set K1 : ℝ := (Bh * CR + CR * Kw + Ww * Kn) + (Bh * CR + h * (2 ^ h * (Kn + h * CR * Km)))
    with hK1
  set A : ℝ := max 1 (2 * CS * ((D + 1) * 2 ^ D)) with hA
  have hCO1 : 1 ≤ CO' := le_max_left _ _
  have hA1 : 1 ≤ A := le_max_left _ _
  have hK10 : 0 < K1 := by
    have : 0 < Bh * CR := by positivity
    have : 0 ≤ CR * Kw + Ww * Kn := by positivity
    have : 0 ≤ (h : ℝ) * (2 ^ h * (Kn + h * CR * Km)) := by positivity
    rw [hK1]
    linarith
  set ρ : ℝ := min (1 / 32) (min ρR ρS) with hρ
  refine ⟨min δR δS, ρ, 2 * K1 * A, lt_min hδR hδS,
    lt_min (by norm_num) (lt_min hρR hρS), by positivity, fun j hj => ?_⟩
  set K : ℕ := 2 * DP + h + 1 + h * DP with hK
  refine ⟨D + j * K, ?_⟩
  intro G _ _ P δ hPl hδ r hr f c B hf hc
  have hδ0 : 0 ≤ δ := (hPl.1 0).trans (hPl.2.2 0)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hc 0)
  have hρ32 : ρ ≤ 1 / 32 := min_le_left _ _
  have hρR' : ρ ≤ ρR := (min_le_right _ _).trans (min_le_left _ _)
  have hρS' : ρ ≤ ρS := (min_le_right _ _).trans (min_le_right _ _)
  let U := {p : ℂ // NearPar lam ρ r p}
  let z : U → ℂ := Subtype.val
  have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 := by
    unfold sOf
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  -- the sizes of the parameters
  set m : ℂ := (uOf lam : ℂ) + r with hm
  have hm1 : ‖m - 1‖ ≤ 1 / 32 := by
    have : m - 1 = r - (sOf lam : ℂ) := by
      rw [hm, uOf, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [this]
    exact hr.trans hρ32
  have hmlo : 31 / 32 ≤ ‖m‖ := by
    have := norm_sub_norm_le (1 : ℂ) m
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hmhi : ‖m‖ ≤ 33 / 32 := by
    have := norm_le_norm_sub_add m 1
    rw [norm_one] at this
    linarith
  have hp : ∀ p : U, 1 / 32 ≤ ‖z p‖ ∧ ‖z p‖ ≤ 33 / 32 := fun p => by
    obtain ⟨-, x, hx, hpx⟩ := p.2
    have hx0 : ‖(x : ℂ)‖ = x := Complex.norm_of_nonneg (le_trans (by norm_num) hx.1)
    have h1 := norm_sub_norm_le (x : ℂ) p.1
    have h2 := norm_le_norm_sub_add p.1 (x : ℂ)
    rw [hx0, norm_sub_rev] at h1
    rw [hx0] at h2
    exact ⟨by linarith [hx.1, hpx.trans hρ32], by linarith [hx.2, hpx.trans hρ32]⟩
  have hz : ∀ p : U, z p ≠ 0 := fun p =>
    norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (hp p).1)
  have hm0 : m ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hmlo)
  have hbdef : ∀ p : U, bOf lam r (z p) = z p * m := fun p => rfl
  have hbnorm : ∀ p : U, ‖z p * m‖ ≤ 2 ∧ 1 / 34 ≤ ‖z p * m‖ := fun p => by
    rw [norm_mul]
    exact ⟨(mul_le_mul (hp p).2 hmhi (norm_nonneg _) (by norm_num)).trans (by norm_num),
      le_trans (by norm_num) (mul_le_mul (hp p).1 hmlo (by norm_num) (norm_nonneg _))⟩
  have hr2 : ‖r‖ ≤ 2 := by
    have := norm_le_norm_sub_add r (sOf lam : ℂ)
    rw [Complex.norm_of_nonneg hs.1] at this
    linarith [hr.trans hρ32, hs.2]
  have hp2 : ∀ p : U, ‖z p‖ ≤ 2 := fun p => (hp p).2.trans (by norm_num)
  have ops := fun p : U => exists_ops (h := h) (P := P) (s := sOf lam) (r := r) (p := z p) (C := CO)
    fun f g B hf hg => by
      have := (op G P δ hPl _ hs r (z p) hr2 (hp2 p)).2.2 f g B hf hg
      exact ⟨this.1, this.2.1, fun c => ⟨(this.2.2.2.2 c).1, (this.2.2.2.2 c).2.1⟩⟩
  choose M ν hM hν using ops
  -- `M` and `ν` are polynomials in `p`
  have polyM : ∀ φ : Bd G h, (fun p : U => M p φ) ∈ Laur z DP := fun φ => by
    obtain ⟨B', hB'⟩ := φ.2
    have H := fun t => (poly G P δ hPl _ hs φ.1 B' hB').1 t
    choose cf hcf heq using H
    have hψ : ∀ j, (fun t => ∑ i ∈ Finset.range (DP + 1), cf t i j * r ^ i) ∈ Bd G h := fun j =>
      ⟨∑ i ∈ Finset.range (DP + 1), CP * B' * ‖r‖ ^ i, fun t =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_right (hcf t i j) (by positivity))⟩
    have : (fun p : U => M p φ) = ∑ j ∈ Finset.range (DP + 1),
        fun p : U => z p ^ (j : ℤ) • (⟨_, hψ j⟩ : Bd G h) := by
      funext p
      refine Subtype.ext (funext fun t => ?_)
      rw [hM, heq t, Finset.sum_comm, Finset.sum_apply, Submodule.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.coe_smul, Pi.smul_apply, zpow_natCast, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    refine Submodule.sum_mem _ fun j hj => laur_gen ?_ _
    have := Finset.mem_range.1 hj
    omega
  have polyν : ∀ φ : Bd G h, (fun p : U => ν p φ) ∈ Laur z DP := fun φ => by
    obtain ⟨B', hB'⟩ := φ.2
    obtain ⟨cf, -, heq⟩ := (poly G P δ hPl _ hs φ.1 B' hB').2.1
    have : (fun p : U => ν p φ) = ∑ j ∈ Finset.range (DP + 1),
        fun p : U => z p ^ (j : ℤ) • ∑ i ∈ Finset.range (DP + 1), cf i j * r ^ i := by
      funext p
      rw [hν, heq, Finset.sum_comm, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [zpow_natCast, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    refine Submodule.sum_mem _ fun j hj => laur_gen ?_ _
    have := Finset.mem_range.1 hj
    omega
  -- the data
  let g : U → Bd G h := fun p => ∑ i ∈ Finset.range (D + 1), z p ^ i • ⟨f i, B, hf i⟩
  let e : U → ℂ := fun p => ∑ i ∈ Finset.range (D + 1), c i * z p ^ i
  have gL : g ∈ Laur z D := by
    have : g = ∑ i ∈ Finset.range (D + 1),
        fun p : U => z p ^ (i : ℤ) • (⟨f i, B, hf i⟩ : Bd G h) := by
      funext p
      simp only [g, Finset.sum_apply, zpow_natCast]
    rw [this]
    refine Submodule.sum_mem _ fun i hi => laur_gen ?_ _
    have := Finset.mem_range.1 hi
    omega
  have eL : e ∈ Laur z D := by
    have : e = ∑ i ∈ Finset.range (D + 1), fun p : U => z p ^ (i : ℤ) • c i := by
      funext p
      simp only [e, Finset.sum_apply, zpow_natCast, smul_eq_mul, mul_comm]
    rw [this]
    refine Submodule.sum_mem _ fun i hi => laur_gen ?_ _
    have := Finset.mem_range.1 hi
    omega
  have pow_le : ∀ (p : U), ∀ i ∈ Finset.range (D + 1), ‖z p ^ i‖ ≤ 2 ^ D := fun p i hi => by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hp2 p) i).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (Finset.mem_range.1 hi)))
  set B0 : ℝ := (D + 1) * 2 ^ D * B with hB0
  have hsumB : ∑ _i ∈ Finset.range (D + 1), 2 ^ D * B = B0 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hB0]
    push_cast
    ring
  -- the rounds
  have iter : ∀ n : ℕ, ∃ (V : U → Bd G h) (a : U → ℂ) (g' : U → Bd G h) (e' : U → ℂ),
      V ∈ Laur z (D + n * K) ∧ a ∈ Laur z (D + n * K) ∧ g' ∈ Laur z (D + n * K) ∧
      e' ∈ Laur z (D + n * K) ∧ ∀ p, V p - M p (V p) + a p • Fb = g p - g' p ∧
        ν p (V p) = e p - e' p ∧ Bdd ((2 * K1 * δ) ^ n * B0) (g' p).1 ∧
        ‖e' p‖ ≤ (2 * K1 * δ) ^ n * B0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, 0, g, e, Submodule.zero_mem _, Submodule.zero_mem _, by simpa using gL,
        by simpa using eL, fun p => ⟨by simp, by simp, ?_, ?_⟩⟩
      · intro t
        rw [pow_zero, one_mul, ← hsumB]
        simp only [g, Submodule.coe_sum, Finset.sum_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
          bdd_smul (pow_le p i hi) (hf i) t)
      · rw [pow_zero, one_mul, ← hsumB]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [norm_mul, mul_comm]
        exact mul_le_mul (pow_le p i hi) (hc i) (norm_nonneg _) (by positivity)
    | succ n ih =>
      obtain ⟨V, a, g', e', VL, aL, gL', eL', H⟩ := ih
      set N := D + n * K with hN
      set E : ℝ := (2 * K1 * δ) ^ n * B0 with hE
      have hE0 : 0 ≤ E := by positivity
      let a0 : U → ℂ := fun p => ν p (g' p) - (1 - z p * m) * e' p
      let q : U → ℂ := fun p => (z p * m)⁻¹ ^ h * e' p
      let w : U → Bd G h := fun p => g' p - a0 p • Fb - ((1 - z p * m) * q p) • Wb
      let V0 : U → Bd G h := fun p => q p • Wb + ∑ k ∈ Finset.range h, (M p ^ k) (w p)
      -- degrees
      have bmul : ∀ (N' : ℕ) (x : U → ℂ), x ∈ Laur z N' →
          (fun p => (1 - z p * m) * x p) ∈ Laur z (N' + 1) := fun N' x hx => by
        have : (fun p => (1 - z p * m) * x p) = x - m • fun p => z p ^ (1 : ℤ) • x p := by
          funext p
          simp only [Pi.sub_apply, Pi.smul_apply, zpow_one, smul_eq_mul]
          ring
        rw [this]
        exact Submodule.sub_mem _ (laur_mono (Nat.le_succ _) hx)
          (Submodule.smul_mem _ _ (laur_zpow hz 1 hx))
      have smulL : ∀ (N' : ℕ) (x : U → ℂ) (φ : Bd G h), x ∈ Laur z N' →
          (fun p => x p • φ) ∈ Laur z N' := fun N' x φ hx =>
        laur_map hz (LinearMap.toSpanSingleton ℂ _ φ) hx
      have qL : q ∈ Laur z (N + h) := by
        have : q = (m⁻¹ ^ h) • fun p => z p ^ (-(h : ℤ)) • e' p := by
          funext p
          simp only [q, Pi.smul_apply, smul_eq_mul, zpow_neg, zpow_natCast, mul_inv, mul_pow,
            inv_pow]
          ring
        rw [this]
        refine Submodule.smul_mem _ _ (laur_mono ?_ (laur_zpow hz _ eL'))
        simp
      have a0L : a0 ∈ Laur z (N + DP + 1) :=
        Submodule.sub_mem _ (laur_mono (Nat.le_succ _) (laur_op hz ν polyν gL'))
          (laur_mono (by omega) (bmul _ _ eL'))
      have wL : w ∈ Laur z (N + DP + h + 1) :=
        Submodule.sub_mem _ (Submodule.sub_mem _ (laur_mono (by omega) gL')
          (laur_mono (by omega) (smulL _ _ Fb a0L)))
          (laur_mono (by omega) (smulL _ _ Wb (bmul _ _ qL)))
      have powL : ∀ k, (fun p => (M p ^ k) (w p)) ∈ Laur z (N + DP + h + 1 + k * DP) := by
        intro k
        induction k with
        | zero => simpa using wL
        | succ k ih =>
          have := laur_op hz M polyM ih
          simp only [pow_succ', Module.End.mul_apply]
          exact laur_mono (by rw [Nat.succ_mul]; omega) this
      have V0L : V0 ∈ Laur z (N + DP + h + 1 + h * DP) := by
        have : V0 = (fun p => q p • Wb)
            + ∑ k ∈ Finset.range h, fun p => (M p ^ k) (w p) := by
          funext p
          simp only [V0, Pi.add_apply, Finset.sum_apply]
        rw [this]
        refine Submodule.add_mem _ (laur_mono (by omega) (smulL _ _ Wb qL))
          (Submodule.sum_mem _ fun k hk => laur_mono ?_ (powL k))
        have := Nat.mul_le_mul_right DP (Finset.mem_range.1 hk).le
        omega
      have hN' : D + (n + 1) * K = N + DP + h + 1 + h * DP + DP := by
        rw [hN, hK, Nat.succ_mul]
        omega
      have le1 : N + DP + h + 1 + h * DP ≤ D + (n + 1) * K := by omega
      have le2 : N ≤ D + (n + 1) * K := by omega
      let g1 : U → Bd G h := fun p => g' p - (V0 p - M p (V0 p) + a0 p • Fb)
      let e1 : U → ℂ := fun p => e' p - ν p (V0 p)
      refine ⟨V + V0, a + a0, g1, e1,
        Submodule.add_mem _ (laur_mono le2 VL) (laur_mono le1 V0L),
        Submodule.add_mem _ (laur_mono le2 aL) (laur_mono (by omega) a0L), ?_, ?_, fun p => ?_⟩
      · refine Submodule.sub_mem _ (laur_mono le2 gL') (Submodule.add_mem _
          (Submodule.sub_mem _ (laur_mono le1 V0L) (hN' ▸ laur_op hz M polyM V0L))
          (laur_mono (by omega) (smulL _ _ Fb a0L)))
      · exact Submodule.sub_mem _ (laur_mono le2 eL') (hN' ▸ laur_op hz ν polyν V0L)
      obtain ⟨eq1, eq2, gb, eb⟩ := H p
      have near : NearPar lam ρR r (z p) :=
        ⟨p.2.1.trans hρR', p.2.2.imp fun x hx => ⟨hx.1, hx.2.trans hρR'⟩⟩
      have R := rank G P δ hPl (hδ.trans (min_le_left _ _)) r (z p) near
      have O := op G P δ hPl _ hs r (z p) hr2 (hp2 p)
      have iterM : ∀ (k : ℕ) (φ : Bd G h),
          ((M p ^ k) φ).1 = (meanOp P (sOf lam) r (z p))^[k] φ.1 := fun k φ => by
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', Module.End.mul_apply, hM, ih, Function.iterate_succ_apply']
      have hb0 : z p * m ≠ 0 := mul_ne_zero (hz p) hm0
      have res := residual (h := h) (M := M p) (ν := ν p) (b := z p * m) (β := (z p * m)⁻¹)
        (δ := δ) (E := E) (CO := CO') (CR := CR) (Bh := Bh) hCO1 hCR.le hδ0 hE0
        (by
          rw [norm_pow, norm_inv, hBh]
          refine pow_le_pow_left₀ (by positivity) ?_ h
          exact inv_le_of_inv_le₀ (by norm_num) (le_trans (by norm_num) (hbnorm p).2))
        (by rw [← mul_pow, mul_inv_cancel₀ hb0, one_pow]) (hbnorm p).1
        (by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one]
          linarith [(hbnorm p).1])
        (fun φ B' hφ => by
          rw [hM]
          have hB' : 0 ≤ B' := (norm_nonneg _).trans (hφ fun _ => blank)
          exact bdd_mono (O.2.2 φ.1 φ.1 B' hφ hφ).1
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hB'))
        (fun φ B' hφ => by
          rw [hν]
          have hB' : 0 ≤ B' := (norm_nonneg _).trans (hφ fun _ => blank)
          exact (O.2.2 φ.1 φ.1 B' hφ hφ).2.1.trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hB'))
        (by rw [hν]; exact O.1)
        (fun φ B' hφ t => by
          rw [iterM, hν]
          exact (R.1 φ.1 B' hφ).1 t)
        (fun φ B' hφ => by
          rw [hν, hν, hM]
          exact (R.1 φ.1 B' hφ).2)
        (fun t => by
          change ‖(M p Wb).1 t - (z p * m) * (Wb : Bd G h).1 t‖ ≤ CR * δ
          rw [hM]
          exact R.2.1 t)
        (by rw [hν]; exact R.2.2)
        (g' p) (e' p) gb eb (a := a0 p) rfl (w := w p) (V := V0 p) rfl rfl
      have hstep : K1 * δ * E ≤ (2 * K1 * δ) ^ (n + 1) * B0 := by
        rw [pow_succ', mul_assoc (2 * K1 * δ), ← hE]
        have : 0 ≤ K1 * δ * E := by positivity
        nlinarith
      refine ⟨?_, ?_, bdd_mono res.1 hstep, res.2.trans hstep⟩
      · simp only [Pi.add_apply, map_add, add_smul, g1]
        rw [show g p - (g' p - (V0 p - M p (V0 p) + a0 p • Fb))
          = (g p - g' p) + (V0 p - M p (V0 p) + a0 p • Fb) by abel, ← eq1]
        abel
      · simp only [Pi.add_apply, map_add, e1]
        rw [eq2]
        ring
  obtain ⟨V, a, g', e', VL, aL, -, -, H⟩ := iter j
  obtain ⟨Vk, hVk⟩ := laur_coeffs VL
  obtain ⟨ak, hak⟩ := laur_coeffs aL
  refine ⟨fun k => (Vk k).1, ak, fun p hpn Vt at' hsol => ?_⟩
  let q : U := ⟨p, hpn⟩
  obtain ⟨eq1, eq2, gb, eb⟩ := H q
  set E : ℝ := (2 * K1 * δ) ^ j * B0 with hE
  have hE0 : 0 ≤ E := by positivity
  obtain ⟨⟨BV, hBV⟩, heq, hnu⟩ := hsol
  let Vb : Bd G h := ⟨Vt, BV, hBV⟩
  have near : NearPar lam ρS r p :=
    ⟨hpn.1.trans hρS', hpn.2.imp fun x hx => ⟨hx.1, hx.2.trans hρS'⟩⟩
  obtain ⟨V', a', -, hV', ha', huniq⟩ := sys G P δ hPl (hδ.trans (min_le_right _ _)) r p near
    (g' q).1 (e' q) E gb
  have eqV : Vb - M q Vb + at' • Fb = g q := by
    refine Subtype.ext (funext fun t => ?_)
    change Vt t - (M q Vb).1 t + at' * Ffun t = (g q).1 t
    rw [hM]
    refine (heq t).trans ?_
    simp only [g, Submodule.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hd : IsSol P (sOf lam) r p (g' q).1 (e' q) (Vb - V q).1 (at' - a q) := by
    have eqd : (Vb - V q) - M q (Vb - V q) + (at' - a q) • Fb = g' q :=
      sub_sol (M q) eqV eq1
    refine ⟨(Vb - V q).2, fun t => ?_, ?_⟩
    · have := congrFun (congrArg Subtype.val eqd) t
      change (Vb - V q).1 t - (M q (Vb - V q)).1 t + (at' - a q) * Ffun t = (g' q).1 t at this
      rwa [hM] at this
    · have hVnu : ν q Vb = e q := (hν q Vb).trans hnu
      exact (hν q _).symm.trans (by rw [map_sub, hVnu, eq2, sub_sub_cancel])
  obtain ⟨h1, h2⟩ := huniq _ _ hd
  have fin : CS * (E + ‖e' q‖) ≤ (2 * K1 * A * δ) ^ j * B := by
    have h3 : 2 * CS * ((D + 1) * 2 ^ D) ≤ A ^ j :=
      (le_max_right _ _).trans (le_self_pow₀ hA1 (by omega))
    have h4 : 0 ≤ (2 * K1 * δ) ^ j * B := by positivity
    calc CS * (E + ‖e' q‖) ≤ CS * (E + E) := by gcongr
      _ = 2 * CS * ((D + 1) * 2 ^ D) * ((2 * K1 * δ) ^ j * B) := by
        rw [hE, hB0]
        ring
      _ ≤ A ^ j * ((2 * K1 * δ) ^ j * B) := mul_le_mul_of_nonneg_right h3 h4
      _ = (2 * K1 * A * δ) ^ j * B := by
        rw [← mul_assoc, ← mul_pow]
        ring
  have Veq : ∀ t, ∑ k ∈ Finset.Icc (-((D + j * K : ℕ) : ℤ)) (D + j * K : ℕ), (Vk k).1 t * p ^ k
      = (V q).1 t := fun t => by
    rw [hVk q, Submodule.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have aeq : ∑ k ∈ Finset.Icc (-((D + j * K : ℕ) : ℤ)) (D + j * K : ℕ), ak k * p ^ k = a q := by
    rw [hak q]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine ⟨fun t => ?_, ?_⟩
  · rw [Veq]
    refine le_trans ?_ fin
    have := hV' t
    rwa [← h1] at this
  · rw [aeq, h2]
    exact ha'.trans fin

end StageB
end ArwLongrange
