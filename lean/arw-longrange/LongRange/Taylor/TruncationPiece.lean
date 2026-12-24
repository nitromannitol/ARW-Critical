/-
`A_h` is a fixed polynomial in `r` and finitely many moments `ν M ^ i W`, `ν M ^ i F`, up to
`C δ ^ q`.

The solution `V` of the augmented system satisfies `V = V₀ + T V`, where `T` is linear with norm
`O(δ)`, and `T` sends a combination of the columns `M ^ i W`, `M ^ i F` to such a combination whose
coefficients are polynomials in `r` and the moments. So `V` is cut after `q` terms.
-/
import LongRange.StageBTaylor
import LongRange.Tree.OperatorPiece
import LongRange.Tree.RankPiece
import LongRange.Tree.SystemPiece

open scoped ENNReal

namespace ArwLongrange
namespace StageB

namespace TruncationAux

/-! ## Operators on bounded functions -/

section Bounded

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ}

/-- The bounded functions on states. -/
noncomputable abbrev E (G : Type) (h : ℕ) := lp (fun _ : TState G h => ℂ) ∞

/-- A bounded function as an element of `E`. -/
noncomputable def mk (f : TState G h → ℂ) {B : ℝ} (hf : Bdd B f) : E G h :=
  ⟨f, memℓp_infty ⟨B, by rintro _ ⟨t, rfl⟩; exact hf t⟩⟩

omit [AddCommGroup G] [DecidableEq G] in
lemma bdd_norm (x : E G h) : Bdd ‖x‖ (x : TState G h → ℂ) := fun t =>
  lp.norm_apply_le_norm ENNReal.top_ne_zero x t

omit [AddCommGroup G] [DecidableEq G] in
lemma norm_le {x : E G h} {B : ℝ} (hB : 0 ≤ B) (hx : Bdd B (x : TState G h → ℂ)) : ‖x‖ ≤ B :=
  lp.norm_le_of_forall_le hB hx

omit [DecidableEq G] in
lemma bdd_W : Bdd (∑ _i ∈ Finset.Ico (2 ^ (h - 1)) (2 ^ h), (2 : ℝ))
    (Wfun : TState G h → ℂ) := by
  intro t
  rw [Wfun, Complex.norm_natCast, frontier, Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · have := (t.tree i).kids.isLt
    exact_mod_cast (by omega : ((t.tree i).kids : ℕ) ≤ 2)
  · simp

omit [DecidableEq G] in
lemma bdd_F : Bdd 1 (Ffun : TState G h → ℂ) := by
  intro t
  unfold Ffun
  split_ifs <;> simp

end Bounded

/-! ## The formal columns -/

section Formal

open Polynomial

/-- The variables of `Φ`. -/
abbrev Var (N : ℕ) := Fin 3 ⊕ Fin (N + 1) ⊕ Fin (N + 1)

/-- The coefficients. -/
abbrev R (N : ℕ) := MvPolynomial (Var N) ℂ

variable (N h : ℕ) (u : ℂ)

/-- `ν` of the combination of the columns `M ^ i W` with the coefficients of `A`. -/
noncomputable def momW (A : (R N)[X]) : R N :=
  ∑ i : Fin (N + 1), A.coeff i * MvPolynomial.X (Sum.inr (Sum.inl i))

/-- The same for the columns `M ^ i F`. -/
noncomputable def momF (A : (R N)[X]) : R N :=
  ∑ i : Fin (N + 1), A.coeff i * MvPolynomial.X (Sum.inr (Sum.inr i))

/-- The mean number `u + r` of children. -/
noncomputable def bVar : R N := MvPolynomial.C u + MvPolynomial.X (Sum.inl 0)

/-- `∑_{k < h} M ^ k`. -/
noncomputable def geo : (R N)[X] := ∑ k ∈ Finset.range h, X ^ k

/-- `ν` of a pair of columns. -/
noncomputable def mom (x : (R N)[X] × (R N)[X]) : R N := momW N x.1 + momF N x.2

/-- `ν M` of a pair of columns. -/
noncomputable def momM (x : (R N)[X] × (R N)[X]) : R N := mom N (X * x.1, X * x.2)

/-- `T` on a pair of columns. -/
noncomputable def step (x : (R N)[X] × (R N)[X]) : (R N)[X] × (R N)[X] :=
  (X ^ h * x.1 - C (mom N x), X ^ h * x.2 - C (momM N x - bVar N u * mom N x) * geo N h)

/-- `V₀ = W - (b - 1) ∑_{k < h} M ^ k F`. -/
noncomputable def start : (R N)[X] × (R N)[X] := (1, -(C (bVar N u - 1) * geo N h))

/-- The first `q` terms. -/
noncomputable def cut (q : ℕ) : (R N)[X] × (R N)[X] :=
  ∑ j ∈ Finset.range q, (step N h u)^[j] (start N h u)

/-- The polynomial `Φ`. -/
noncomputable def Phi (q : ℕ) : R N := 1 - momM N (cut N h u q)

/-- Both columns have degree at most `d`. -/
def Deg (d : ℕ) (x : (R N)[X] × (R N)[X]) : Prop := x.1.natDegree ≤ d ∧ x.2.natDegree ≤ d

lemma natDegree_geo : (geo N h).natDegree ≤ h - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (natDegree_X_pow_le k).trans (by have := Finset.mem_range.1 hk; omega)

lemma natDegree_C_geo (c : R N) : (C c * geo N h).natDegree ≤ h - 1 :=
  (natDegree_C_mul_le _ _).trans (natDegree_geo N h)

lemma deg_start : Deg N (h - 1) (start N h u) :=
  ⟨by simp [start], by
    rw [start, natDegree_neg]
    exact natDegree_C_geo N h _⟩

lemma deg_step {d : ℕ} (hd : h - 1 ≤ d) {x : (R N)[X] × (R N)[X]} (hx : Deg N d x) :
    Deg N (d + h) (step N h u x) := by
  have hX : ∀ A : (R N)[X], A.natDegree ≤ d → (X ^ h * A).natDegree ≤ d + h := fun A hA =>
    natDegree_mul_le.trans (by have := natDegree_X_pow_le (R := R N) h; omega)
  constructor
  · exact natDegree_sub_le_of_le (hX _ hx.1) (natDegree_C _).le |>.trans (by omega)
  · exact natDegree_sub_le_of_le (hX _ hx.2) (natDegree_C_geo N h _) |>.trans (by omega)

lemma deg_iterate (j : ℕ) : Deg N (j * h + (h - 1)) ((step N h u)^[j] (start N h u)) := by
  induction j with
  | zero => simpa using deg_start N h u
  | succ j ih =>
    have := deg_step N h u (by omega) ih
    rw [Function.iterate_succ_apply', Nat.succ_mul]
    rwa [Nat.add_right_comm]

lemma deg_cut (hh : 1 ≤ h) (q : ℕ) : Deg N (q * h - 1) (cut N h u q) := by
  have H : ∀ j ∈ Finset.range q, Deg N (q * h - 1) ((step N h u)^[j] (start N h u)) := by
    intro j hj
    have h1 : (j + 1) * h ≤ q * h := Nat.mul_le_mul_right h (Finset.mem_range.1 hj)
    rw [Nat.succ_mul] at h1
    have h2 := deg_iterate N h u j
    exact ⟨h2.1.trans (by omega), h2.2.trans (by omega)⟩
  constructor
  · rw [cut, Prod.fst_sum]
    exact natDegree_sum_le_of_forall_le _ _ fun j hj => (H j hj).1
  · rw [cut, Prod.snd_sum]
    exact natDegree_sum_le_of_forall_le _ _ fun j hj => (H j hj).2

end Formal

/-! ## Evaluation -/

section Eval

open Polynomial

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {N : ℕ} (h : ℕ) (u : ℂ)
  (M : V →L[ℂ] V) (ν : V →L[ℂ] ℂ) (w φ : V) (pt : Var N → ℂ)

/-- The vector of a pair of columns. -/
noncomputable def interp (x : (R N)[X] × (R N)[X]) : V :=
  aeval M (x.1.map (MvPolynomial.eval pt)) w + aeval M (x.2.map (MvPolynomial.eval pt)) φ

/-- `∑_{k < h} M ^ k F`. -/
noncomputable def sumF : V := ∑ k ∈ Finset.range h, (M ^ k) φ

/-- `T` on vectors. -/
noncomputable def T : V →L[ℂ] V :=
  M ^ h - ν.smulRight w
    - (ν.comp M - (u + pt (Sum.inl 0)) • ν).smulRight (sumF h M φ)

lemma T_apply (x : V) : T h u M ν w φ pt x
    = (M ^ h) x - ν x • w - (ν (M x) - (u + pt (Sum.inl 0)) * ν x) • sumF h M φ := by
  simp [T]

lemma interp_add (x y : (R N)[X] × (R N)[X]) :
    interp M w φ pt (x + y) = interp M w φ pt x + interp M w φ pt y := by
  simp only [interp, Prod.fst_add, Prod.snd_add, Polynomial.map_add, map_add,
    add_apply]
  abel

lemma interp_sum (s : Finset ℕ) (x : ℕ → (R N)[X] × (R N)[X]) :
    interp M w φ pt (∑ j ∈ s, x j) = ∑ j ∈ s, interp M w φ pt (x j) := by
  induction s using Finset.induction_on with
  | empty => simp [interp]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, interp_add, ih]

lemma aeval_apply_eq (A : (R N)[X]) (hA : A.natDegree ≤ N) (v : V) :
    aeval M (A.map (MvPolynomial.eval pt)) v
      = ∑ i : Fin (N + 1), MvPolynomial.eval pt (A.coeff i) • (M ^ (i : ℕ)) v := by
  rw [aeval_eq_sum_range' (n := N + 1) (natDegree_map_le.trans_lt (by omega)),
    sum_apply, ← Fin.sum_univ_eq_sum_range]
  simp [coeff_map]

lemma eval_mom (hw : ∀ i : Fin (N + 1), pt (Sum.inr (Sum.inl i)) = ν ((M ^ (i : ℕ)) w))
    (hφ : ∀ i : Fin (N + 1), pt (Sum.inr (Sum.inr i)) = ν ((M ^ (i : ℕ)) φ))
    {x : (R N)[X] × (R N)[X]} (hx : Deg N N x) :
    MvPolynomial.eval pt (mom N x) = ν (interp M w φ pt x) := by
  rw [interp, aeval_apply_eq M pt _ hx.1, aeval_apply_eq M pt _ hx.2]
  simp only [mom, momW, momF, map_add, map_sum, map_mul, MvPolynomial.eval_X, map_smul,
    smul_eq_mul, hw, hφ]

lemma interp_X_mul (x : (R N)[X] × (R N)[X]) :
    interp M w φ pt (X * x.1, X * x.2) = M (interp M w φ pt x) := by
  simp [interp, Polynomial.map_mul]

lemma eval_momM (hw : ∀ i : Fin (N + 1), pt (Sum.inr (Sum.inl i)) = ν ((M ^ (i : ℕ)) w))
    (hφ : ∀ i : Fin (N + 1), pt (Sum.inr (Sum.inr i)) = ν ((M ^ (i : ℕ)) φ))
    {d : ℕ} (hd : d + 1 ≤ N) {x : (R N)[X] × (R N)[X]} (hx : Deg N d x) :
    MvPolynomial.eval pt (momM N x) = ν (M (interp M w φ pt x)) := by
  have hX : ∀ A : (R N)[X], A.natDegree ≤ d → (X * A).natDegree ≤ N := fun A hA =>
    natDegree_mul_le.trans (by have := natDegree_X_le (R := R N); omega)
  rw [momM, eval_mom M ν w φ pt hw hφ ⟨hX _ hx.1, hX _ hx.2⟩, interp_X_mul]

lemma aeval_geo : aeval M ((geo N h).map (MvPolynomial.eval pt)) φ = sumF h M φ := by
  simp [geo, sumF, Polynomial.map_sum]

lemma interp_start :
    interp M w φ pt (start N h u) = w - (u + pt (Sum.inl 0) - 1) • sumF h M φ := by
  have e : MvPolynomial.eval pt (bVar N u - 1) = u + pt (Sum.inl 0) - 1 := by simp [bVar]
  simp only [interp, start, Polynomial.map_one, map_one, Polynomial.map_neg, Polynomial.map_mul,
    map_C, e, map_neg, map_mul, aeval_C, neg_apply,
    one_apply_eq_self, mul_apply_eq_comp,
    Algebra.algebraMap_eq_smul_one, smul_apply, aeval_geo,
    ← sub_eq_add_neg]

lemma interp_step (hw : ∀ i : Fin (N + 1), pt (Sum.inr (Sum.inl i)) = ν ((M ^ (i : ℕ)) w))
    (hφ : ∀ i : Fin (N + 1), pt (Sum.inr (Sum.inr i)) = ν ((M ^ (i : ℕ)) φ))
    {d : ℕ} (hd : d + 1 ≤ N) {x : (R N)[X] × (R N)[X]} (hx : Deg N d x) :
    interp M w φ pt (step N h u x) = T h u M ν w φ pt (interp M w φ pt x) := by
  have h1 := eval_mom M ν w φ pt hw hφ (x := x) ⟨hx.1.trans (by omega), hx.2.trans (by omega)⟩
  have h2 := eval_momM M ν w φ pt hw hφ hd hx
  have e : MvPolynomial.eval pt (momM N x - bVar N u * mom N x)
      = ν (M (interp M w φ pt x)) - (u + pt (Sum.inl 0)) * ν (interp M w φ pt x) := by
    simp [bVar, h1, h2]
  rw [T_apply, ← e, ← h1]
  simp only [interp, step, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X,
    map_C, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_add, sub_apply,
    mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one, smul_apply,
    one_apply_eq_self, aeval_geo]
  module

/-- The error after `q` terms. -/
lemma error (hw : ∀ i : Fin (N + 1), pt (Sum.inr (Sum.inl i)) = ν ((M ^ (i : ℕ)) w))
    (hφ : ∀ i : Fin (N + 1), pt (Sum.inr (Sum.inr i)) = ν ((M ^ (i : ℕ)) φ))
    (hh : 1 ≤ h) {q : ℕ} (hq : 1 ≤ q) (hN : N = q * h) (hν : ν φ = 1) {X : V} {a : ℂ}
    (hsys : X - M X + a • φ = 0) (hX : ν X = 1) :
    -a - MvPolynomial.eval pt (Phi N h u q) = -ν (M ((T h u M ν w φ pt ^ q) X)) := by
  have hqh : 1 ≤ q * h := Nat.mul_le_mul hq hh
  have ha : a = ν (M X) - 1 := by
    have := congrArg ν hsys
    rw [map_add, map_sub, map_smul, hX, hν, smul_eq_mul, mul_one, map_zero] at this
    linear_combination this
  have hMX : M X = X + a • φ := by
    rw [← sub_eq_zero, ← neg_eq_zero, ← hsys]
    abel
  have hpow : ∀ n, X = (M ^ n) X - a • sumF n M φ := by
    intro n
    induction n with
    | zero => simp [sumF]
    | succ n ih =>
      have e : (M ^ (n + 1)) X = (M ^ n) X + a • (M ^ n) φ := by
        rw [pow_succ, mul_apply_eq_comp, hMX, map_add, map_smul]
      have es : sumF (n + 1) M φ = sumF n M φ + (M ^ n) φ := Finset.sum_range_succ _ _
      rw [e, es, smul_add]
      nth_rewrite 1 [ih]
      abel
  have hfix : X = interp M w φ pt (start N h u) + T h u M ν w φ pt X := by
    rw [interp_start h u M w φ pt, T_apply, hX]
    nth_rewrite 1 [hpow h]
    rw [ha]
    module
  have hsum : ∀ n, n ≤ q → X = ∑ j ∈ Finset.range n,
      interp M w φ pt ((step N h u)^[j] (start N h u)) + (T h u M ν w φ pt ^ n) X := by
    have hit : ∀ j, j < q → interp M w φ pt ((step N h u)^[j] (start N h u))
        = (T h u M ν w φ pt ^ j) (interp M w φ pt (start N h u)) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        have h1 : (j + 1 + 1) * h ≤ q * h := Nat.mul_le_mul_right h hj
        rw [Nat.succ_mul, Nat.succ_mul] at h1
        rw [Function.iterate_succ_apply', interp_step h u M ν w φ pt hw hφ
          (d := j * h + (h - 1)) (by omega) (deg_iterate N h u j), ih (by omega), pow_succ',
          mul_apply_eq_comp]
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have e : (T h u M ν w φ pt ^ n) X
          = interp M w φ pt ((step N h u)^[n] (start N h u))
            + (T h u M ν w φ pt ^ (n + 1)) X := by
        rw [hit n hn, pow_succ, mul_apply_eq_comp, ← map_add, ← hfix]
      rw [Finset.sum_range_succ, add_assoc, ← e]
      exact ih (by omega)
  have hcut : X = interp M w φ pt (cut N h u q) + (T h u M ν w φ pt ^ q) X := by
    rw [cut, interp_sum]
    exact hsum q le_rfl
  have hΦ : MvPolynomial.eval pt (Phi N h u q)
      = 1 - ν (M (interp M w φ pt (cut N h u q))) := by
    rw [Phi, map_sub, map_one,
      eval_momM M ν w φ pt hw hφ (d := q * h - 1) (by omega) (deg_cut N h u hh q)]
  have hc : interp M w φ pt (cut N h u q) = X - (T h u M ν w φ pt ^ q) X :=
    eq_sub_of_add_eq hcut.symm
  rw [hΦ, hc, map_sub, map_sub, ha]
  ring

end Eval

end TruncationAux

open TruncationAux in
theorem TruncationPiece_holds : TruncationPiece := by
  intro hrank hsys h hh lam hlam q hq
  obtain ⟨δR, ρR, CR, hδR, hρR, hCR, HR⟩ := hrank h hh lam hlam
  obtain ⟨δS, ρS, CS, hδS, hρS, hCS, HS⟩ := hsys h hh lam hlam
  obtain ⟨Cop, hCop, HO⟩ := OperatorPiece_holds h hh
  set K : ℝ := CR * (1 + ∑ k ∈ Finset.range h, Cop ^ k) with hK
  have hK0 : 0 < K := by
    have : 0 ≤ ∑ k ∈ Finset.range h, Cop ^ k := Finset.sum_nonneg fun k _ => pow_nonneg hCop.le _
    positivity
  refine ⟨q * h, Phi (q * h) h (uOf lam) q, min δR δS, min (min ρR ρS) 1,
    Cop * (Cop * (K ^ q * CS)), lt_min hδR hδS, lt_min (lt_min hρR hρS) one_pos,
    by positivity, ?_⟩
  intro G _ _ P δ hP hδ r hr
  have hs0 : 0 ≤ sOf lam := div_nonneg hlam.le (by linarith)
  have hs1 : sOf lam ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hrR : ‖r - (sOf lam : ℂ)‖ ≤ ρR :=
    hr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrS : ‖r - (sOf lam : ℂ)‖ ≤ ρS :=
    hr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr2 : ‖r‖ ≤ 2 := by
    have h1 := norm_le_norm_add_norm_sub' r (sOf lam : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0] at h1
    linarith [hr.trans (min_le_right _ _)]
  have hnear : ∀ ρ, 0 < ρ → ‖r - (sOf lam : ℂ)‖ ≤ ρ → NearPar lam ρ r 1 := fun ρ hρ h1 =>
    ⟨h1, 1, ⟨by norm_num, le_rfl⟩, by simpa using hρ.le⟩
  have hδ0 : 0 ≤ δ := (hP.1 0).trans (hP.2.2 0)
  have O := HO G P δ hP (sOf lam) ⟨hs0, hs1⟩ r 1 hr2 (by norm_num)
  obtain ⟨hνF, -, O⟩ := O
  have h0 : Bdd 0 (fun _ : TState G h => (0 : ℂ)) := fun _ => by simp
  have hM0 : ∀ t, meanOp P (sOf lam) r 1 (fun _ : TState G h => (0 : ℂ)) t = 0 := by
    intro t
    have := ((O _ _ 0 h0 h0).2.2.2.2 1).1 t
    simpa using this
  have hν0 : nu P (sOf lam) r 1 (fun _ : TState G h => (0 : ℂ)) = 0 := by
    have := ((O _ _ 0 h0 h0).2.2.2.2 1).2.1
    simpa using this
  have hMb : ∀ x : E G h, Bdd (Cop * ‖x‖) (meanOp P (sOf lam) r 1 x) := fun x =>
    (O _ _ _ (bdd_norm x) (bdd_norm x)).1
  have hlin : ∀ (x y : E G h) (c : ℂ),
      (∀ t, meanOp P (sOf lam) r 1 (fun z => c * x z + y z) t
        = c * meanOp P (sOf lam) r 1 x t + meanOp P (sOf lam) r 1 y t) ∧
      nu P (sOf lam) r 1 (fun z => c * x z + y z)
        = c * nu P (sOf lam) r 1 x + nu P (sOf lam) r 1 y := by
    intro x y c
    have H := (O x y (max ‖x‖ ‖y‖) (fun t => (bdd_norm x t).trans (le_max_left _ _))
      (fun t => (bdd_norm y t).trans (le_max_right _ _))).2.2.2.2 c
    exact ⟨H.1, H.2.1⟩
  have hadd : ∀ x y : E G h, ⇑(x + y) = fun z => 1 * x z + y z := fun x y => by
    funext z
    rw [lp.coeFn_add, Pi.add_apply, one_mul]
  have hsmul : ∀ (c : ℂ) (x : E G h), ⇑(c • x) = fun z => c * x z + (0 : E G h) z := fun c x => by
    funext z
    rw [lp.coeFn_smul, lp.coeFn_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, add_zero]
  have hz : ⇑(0 : E G h) = fun _ => (0 : ℂ) := by
    rw [lp.coeFn_zero]
    rfl
  let Mₗ : E G h →ₗ[ℂ] E G h :=
    { toFun := fun x => mk _ (hMb x)
      map_add' := fun x y => by
        refine lp.ext (funext fun t => ?_)
        change meanOp P (sOf lam) r 1 (⇑(x + y)) t
          = meanOp P (sOf lam) r 1 x t + meanOp P (sOf lam) r 1 y t
        rw [hadd, (hlin x y 1).1, one_mul]
      map_smul' := fun c x => by
        refine lp.ext (funext fun t => ?_)
        change meanOp P (sOf lam) r 1 (⇑(c • x)) t = c * meanOp P (sOf lam) r 1 x t
        rw [hsmul, (hlin x 0 c).1, hz, hM0, add_zero] }
  let νₗ : E G h →ₗ[ℂ] ℂ :=
    { toFun := fun x => nu P (sOf lam) r 1 x
      map_add' := fun x y => by rw [hadd, (hlin x y 1).2, one_mul]
      map_smul' := fun c x => by
        rw [hsmul, (hlin x 0 c).2, hz, hν0, add_zero, RingHom.id_apply, smul_eq_mul] }
  have hMn : ∀ x : E G h, ‖Mₗ x‖ ≤ Cop * ‖x‖ := fun x =>
    norm_le (by positivity) (hMb x)
  have hνn : ∀ x : E G h, ‖νₗ x‖ ≤ Cop * ‖x‖ := fun x =>
    (O _ _ _ (bdd_norm x) (bdd_norm x)).2.1
  let M : E G h →L[ℂ] E G h := Mₗ.mkContinuous Cop hMn
  let ν : E G h →L[ℂ] ℂ := νₗ.mkContinuous Cop hνn
  let w : E G h := mk Wfun bdd_W
  let φ : E G h := mk Ffun bdd_F
  have hMpow : ∀ (n : ℕ) (x : E G h), ⇑((M ^ n) x) = (meanOp P (sOf lam) r 1)^[n] x := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply', ← ih]
      rfl
  have hMbound : ∀ (n : ℕ) (x : E G h), ‖(M ^ n) x‖ ≤ Cop ^ n * ‖x‖ := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
      exact (hMn _).trans (mul_le_mul_of_nonneg_left ih hCop.le)
  set pt : Var (q * h) → ℂ := Sum.elim
    ![r, ((uOf lam : ℂ) + r)⁻¹, (nu (h := h) P (sOf lam) r 1 Wfun)⁻¹]
    (Sum.elim
      (fun i : Fin (q * h + 1) =>
        nu (h := h) P (sOf lam) r 1 ((meanOp P (sOf lam) r 1)^[i] Wfun))
      (fun i : Fin (q * h + 1) =>
        nu (h := h) P (sOf lam) r 1 ((meanOp P (sOf lam) r 1)^[i] Ffun))) with hpt
  have hptr : pt (Sum.inl 0) = r := rfl
  have hptw : ∀ i : Fin (q * h + 1), pt (Sum.inr (Sum.inl i)) = ν ((M ^ (i : ℕ)) w) := by
    intro i
    change _ = nu P (sOf lam) r 1 (⇑((M ^ (i : ℕ)) w))
    rw [hMpow]
    rfl
  have hptφ : ∀ i : Fin (q * h + 1), pt (Sum.inr (Sum.inr i)) = ν ((M ^ (i : ℕ)) φ) := by
    intro i
    change _ = nu P (sOf lam) r 1 (⇑((M ^ (i : ℕ)) φ))
    rw [hMpow]
    rfl
  -- the solution
  obtain ⟨V, a, hVa, hVb, -, huniq⟩ := HS G P δ hP (hδ.trans (min_le_right _ _)) r 1
    (hnear ρS hρS hrS) (fun _ => 0) 1 0 h0
  have hA : branchA P (sOf lam) r 1 h = -a := by
    have H : ∃ Va : (TState G h → ℂ) × ℂ,
        IsSol P (sOf lam) r 1 (fun _ => 0) 1 Va.1 Va.2 := ⟨(V, a), hVa⟩
    rw [branchA, dite_eq_left H, (huniq _ _ H.choose_spec).2]
  have hVb' : Bdd CS V := fun t => by simpa using hVb t
  let X : E G h := mk V hVb'
  have hXn : ‖X‖ ≤ CS := norm_le hCS.le hVb'
  have hsys' : X - M X + a • φ = 0 := by
    refine lp.ext (funext fun t => ?_)
    rw [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_zero]
    exact hVa.2.1 t
  have hXν : ν X = 1 := hVa.2.2
  have herr := error h (uOf lam : ℂ) M ν w φ pt hptw hptφ hh hq rfl hνF hsys' hXν
  -- the size of `T`
  have hφn : ‖φ‖ ≤ 1 := norm_le zero_le_one bdd_F
  have hS : ‖sumF h M φ‖ ≤ ∑ k ∈ Finset.range h, Cop ^ k := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    exact (hMbound k φ).trans
      ((mul_le_mul_of_nonneg_left hφn (pow_nonneg hCop.le _)).trans_eq (mul_one _))
  have hT : ∀ x : E G h, ‖T h (uOf lam : ℂ) M ν w φ pt x‖ ≤ K * δ * ‖x‖ := by
    intro x
    have H := (HR G P δ hP (hδ.trans (min_le_left _ _)) r 1 (hnear ρR hρR hrR)).1
      x ‖x‖ (bdd_norm x)
    have h1 : ‖(M ^ h) x - ν x • w‖ ≤ CR * δ * ‖x‖ := by
      refine norm_le (by positivity) fun t => ?_
      rw [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, hMpow, smul_eq_mul, mul_comm]
      exact H.1 t
    have h2 : ‖ν (M x) - ((uOf lam : ℂ) + pt (Sum.inl 0)) * ν x‖ ≤ CR * δ * ‖x‖ := by
      have := H.2
      rw [bOf, one_mul] at this
      rw [hptr]
      exact this
    rw [T_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    refine (add_le_add h1 (mul_le_mul h2 hS (norm_nonneg _) (by positivity))).trans_eq ?_
    rw [hK]
    ring
  have hTq : ∀ n, ‖(T h (uOf lam : ℂ) M ν w φ pt ^ n) X‖ ≤ (K * δ) ^ n * CS := by
    intro n
    induction n with
    | zero => simpa using hXn
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
      exact (hT _).trans (mul_le_mul_of_nonneg_left ih (mul_nonneg hK0.le hδ0))
  rw [hA, herr, norm_neg]
  refine (hνn _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((hMn _).trans
    (mul_le_mul_of_nonneg_left (hTq q) hCop.le)) hCop.le).trans_eq ?_
  rw [mul_pow]
  ring

end StageB
end ArwLongrange

#print axioms ArwLongrange.StageB.TruncationPiece_holds
