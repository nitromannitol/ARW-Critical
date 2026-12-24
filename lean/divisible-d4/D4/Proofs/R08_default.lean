-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
eq:default (l.1455-1492): lowering the barrier by `A` changes the value by at most an
`o(1)` in `L¹` as `A → ∞`.  The comparison with the value over a time `δN²` longer is by
dynamic programming, and the mean odometer is concave.
-/
import D4.Pieces.Removal
import D4.Pieces.Scales
import D4.Pieces.Walk
import D4.Proofs.Shared.SvalRec
import Sandpile.Support.HeightLower
import Sandpile.Support.TightD4Covariance

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### The walk operator and its powers -/

private lemma R08_default_op_add (f g : Z4 → ℝ) (x : Z4) :
    LatticeProb.walkOp (fun y => f y + g y) x
      = LatticeProb.walkOp f x + LatticeProb.walkOp g x := by
  unfold LatticeProb.walkOp LatticeProb.nbrSum
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma R08_default_op_const (c : ℝ) (x : Z4) :
    LatticeProb.walkOp (fun _ => c) x = c := by
  unfold LatticeProb.walkOp LatticeProb.nbrSum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private lemma R08_default_op_mono {f g : Z4 → ℝ} (h : ∀ y, f y ≤ g y) (x : Z4) :
    LatticeProb.walkOp f x ≤ LatticeProb.walkOp g x := by
  unfold LatticeProb.walkOp LatticeProb.nbrSum
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => add_le_add (h _) (h _)) ?_
  positivity

private noncomputable def R08_default_it (n : ℕ) (f : Z4 → ℝ) : Z4 → ℝ :=
  Nat.rec f (fun _ g => LatticeProb.walkOp g) n

private lemma R08_default_it_zero (f : Z4 → ℝ) : R08_default_it 0 f = f := rfl

private lemma R08_default_it_succ (n : ℕ) (f : Z4 → ℝ) (x : Z4) :
    R08_default_it (n + 1) f x = LatticeProb.walkOp (R08_default_it n f) x := rfl

private lemma R08_default_it_mono (n : ℕ) : ∀ {f g : Z4 → ℝ}, (∀ y, f y ≤ g y) →
    ∀ x, R08_default_it n f x ≤ R08_default_it n g x := by
  induction n with
  | zero => intro f g h x; exact h x
  | succ n ih => intro f g h x; exact R08_default_op_mono (ih h) x

private lemma R08_default_it_add (n : ℕ) (f g : Z4 → ℝ) :
    ∀ x, R08_default_it n (fun y => f y + g y) x
      = R08_default_it n f x + R08_default_it n g x := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
      intro x
      rw [R08_default_it_succ, R08_default_it_succ, R08_default_it_succ, funext ih,
        R08_default_op_add]

private lemma R08_default_it_const (n : ℕ) (c : ℝ) :
    ∀ x, R08_default_it n (fun _ => c) x = c := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
      intro x
      rw [R08_default_it_succ, funext ih, R08_default_op_const]

private lemma R08_default_it_nonneg (n : ℕ) {f : Z4 → ℝ} (h : ∀ y, 0 ≤ f y) (x : Z4) :
    0 ≤ R08_default_it n f x := by
  have := R08_default_it_mono n (f := fun _ => 0) (g := f) h x
  rwa [R08_default_it_const] at this

/-! ### The deterministic comparison -/

/-- Lowering the obstacle by `c`: the value of the positive part against the value over
a time longer by `l`. -/
private lemma R08_default_compare (Y D : Z4 → ℝ) (c : ℝ) (l : ℕ)
    (hD0 : ∀ y, 0 ≤ D y) (hD : ∀ y, c ≤ Sval Y l y + D y) (j : ℕ) (x : Z4) :
    Sval Y j x - c ≤ Sval (fun y => max (Y y - c) 0) j x ∧
      Sval (fun y => max (Y y - c) 0) j x ≤ Sval Y (j + l) x - c + R08_default_it j D x := by
  set G : Z4 → ℝ := fun y => max (Y y - c) 0 with hG
  -- below
  have low : ∀ (k : ℕ) (y : Z4), Sval Y k y - c ≤ Sval G k y := by
    intro k
    induction k with
    | zero =>
        intro y
        rw [shared_sval_zero, shared_sval_zero]
        exact le_max_left _ _
    | succ k ih =>
        intro y
        rw [shared_sval_succ, shared_sval_succ, ← max_sub_sub_right]
        refine max_le_max (le_max_left _ _) ?_
        have h := R08_default_op_mono (f := fun z => Sval Y k z + -c) (g := Sval G k)
          (fun z => by have := ih z; linarith) y
        rw [R08_default_op_add, R08_default_op_const] at h
        linarith
  -- the payoff is below the value, and iterating the average
  have hpay : ∀ (H : Z4 → ℝ) (k : ℕ) (y : Z4), H y ≤ Sval H k y := by
    intro H k y
    cases k with
    | zero => rw [shared_sval_zero]
    | succ k => rw [shared_sval_succ]; exact le_max_left _ _
  have hav : ∀ (H : Z4 → ℝ) (k : ℕ) (y : Z4),
      LatticeProb.walkOp (Sval H k) y ≤ Sval H (k + 1) y := by
    intro H k y
    rw [shared_sval_succ]
    exact le_max_right _ _
  have hiter : ∀ (k : ℕ) (y : Z4), R08_default_it k (Sval Y l) y ≤ Sval Y (l + k) y := by
    intro k
    induction k with
    | zero => intro y; exact le_of_eq rfl
    | succ k ih =>
        intro y
        rw [R08_default_it_succ]
        exact (R08_default_op_mono ih y).trans (hav Y (l + k) y)
  have up : ∀ (k : ℕ) (y : Z4), Sval G k y ≤ Sval Y (k + l) y - c + R08_default_it k D y := by
    intro k
    induction k with
    | zero =>
        intro y
        rw [shared_sval_zero, Nat.zero_add, R08_default_it_zero]
        refine max_le ?_ ?_
        · have := hpay Y l y
          have := hD0 y
          linarith
        · have := hD y
          linarith
    | succ k ih =>
        intro y
        rw [shared_sval_succ]
        refine max_le (max_le ?_ ?_) ?_
        · have := hpay Y (k + 1 + l) y
          have := R08_default_it_nonneg (k + 1) hD0 y
          linarith
        · have h0 : R08_default_it (k + 1) (fun _ => c) y
              ≤ R08_default_it (k + 1) (fun z => Sval Y l z + D z) y :=
            R08_default_it_mono (k + 1) hD y
          rw [R08_default_it_const, R08_default_it_add] at h0
          have h1 := hiter (k + 1) y
          rw [show l + (k + 1) = k + 1 + l by omega] at h1
          linarith
        · have h := R08_default_op_mono (f := Sval G k)
            (g := fun z => Sval Y (k + l) z + (-c + R08_default_it k D z))
            (fun z => by have := ih z; linarith) y
          rw [R08_default_op_add, R08_default_op_add, R08_default_op_const,
            ← R08_default_it_succ] at h
          have h1 := hav Y (k + l) y
          rw [show k + l + 1 = k + 1 + l by omega] at h1
          linarith
  exact ⟨low j x, up j x⟩

/-! ### Averages of random fields -/

private lemma R08_default_it_integral {P : Measure Ω} (f : Ω → Z4 → ℝ)
    (hf : ∀ y, Integrable (fun ω => f ω y) P) (n : ℕ) :
    ∀ x, Integrable (fun ω => R08_default_it n (f ω) x) P ∧
      ∫ ω, R08_default_it n (f ω) x ∂P = R08_default_it n (fun y => ∫ ω, f ω y ∂P) x := by
  induction n with
  | zero => intro x; exact ⟨hf x, rfl⟩
  | succ n ih =>
      intro x
      have hs : ∀ i : Fin 4, Integrable (fun ω => R08_default_it n (f ω) (x + LatticeProb.unit i)
          + R08_default_it n (f ω) (x - LatticeProb.unit i)) P :=
        fun i => (ih _).1.add (ih _).1
      constructor
      · simp only [R08_default_it_succ, LatticeProb.walkOp, LatticeProb.nbrSum]
        exact (integrable_finsetSum _ fun i _ => hs i).div_const _
      · simp only [R08_default_it_succ, LatticeProb.walkOp, LatticeProb.nbrSum]
        rw [integral_div, integral_finsetSum _ fun i _ => hs i]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_add (ih _).1 (ih _).1, (ih _).2, (ih _).2]

private lemma R08_default_meas (H : Ω → Z4 → ℝ) (hH : ∀ y, Measurable fun ω => H ω y)
    (n : ℕ) : ∀ x, Measurable fun ω => Sval (H ω) n x := by
  induction n with
  | zero =>
      intro x
      simpa only [shared_sval_zero] using hH x
  | succ n ih =>
      intro x
      simp only [shared_sval_succ, LatticeProb.walkOp, LatticeProb.nbrSum]
      exact (hH x).max ((Finset.measurable_sum _ fun i _ => (ih _).add (ih _)).div_const _)

/-! ### The square of the distance to the origin -/

private noncomputable def R08_default_sq (y : Z4) : ℝ := ∑ i, ((y i : ℤ) : ℝ) ^ 2

private lemma R08_default_sq_nonneg (y : Z4) : 0 ≤ R08_default_sq y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma R08_default_sq_toE (y : Z4) : ‖toE y‖ ^ 2 = R08_default_sq y := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Real.norm_eq_abs, sq_abs]
    rfl

private lemma R08_default_sq_op (c : ℝ) (x : Z4) :
    LatticeProb.walkOp (fun y => R08_default_sq y + c) x = R08_default_sq x + 1 + c := by
  have hpair : ∀ i : Fin 4, (R08_default_sq (x + LatticeProb.unit i) + c)
      + (R08_default_sq (x - LatticeProb.unit i) + c) = 2 * R08_default_sq x + 2 + 2 * c := by
    intro i
    have e : R08_default_sq (x + LatticeProb.unit i) + R08_default_sq (x - LatticeProb.unit i)
        = 2 * R08_default_sq x + 2 := by
      unfold R08_default_sq
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ k : Fin 4, (((x + LatticeProb.unit i) k : ℤ) : ℝ) ^ 2
          + (((x - LatticeProb.unit i) k : ℤ) : ℝ) ^ 2
          = 2 * ((x k : ℤ) : ℝ) ^ 2 + (if k = i then 2 else 0) := by
        intro k
        by_cases hk : k = i
        · subst hk
          simp [LatticeProb.unit]
          ring
        · simp [LatticeProb.unit, hk]
          ring
      rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq']
      simp
    linarith
  unfold LatticeProb.walkOp LatticeProb.nbrSum
  rw [Finset.sum_congr rfl fun i _ => hpair i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private lemma R08_default_sq_sval (n : ℕ) :
    ∀ x, Sval R08_default_sq n x = R08_default_sq x + n := by
  induction n with
  | zero => intro x; simp [shared_sval_zero]
  | succ n ih =>
      intro x
      rw [shared_sval_succ, funext ih, R08_default_sq_op]
      push_cast
      rw [max_eq_right (by have := n.cast_nonneg (α := ℝ); linarith)]
      ring

private lemma R08_default_sq_it (a b : ℝ) (n : ℕ) :
    ∀ x, R08_default_it n (fun y => a + b * R08_default_sq y) x
      = a + b * (R08_default_sq x + n) := by
  induction n with
  | zero => intro x; simp [R08_default_it_zero]
  | succ n ih =>
      intro x
      have e : (R08_default_it n fun y => a + b * R08_default_sq y)
          = fun y => (a + b * n) + b * R08_default_sq y := by
        funext y
        rw [ih y]
        ring
      have hm : LatticeProb.walkOp (fun y => b * R08_default_sq y) x
          = b * (R08_default_sq x + 1) := by
        have h := R08_default_sq_op 0 x
        simp only [add_zero] at h
        rw [← h]
        unfold LatticeProb.walkOp LatticeProb.nbrSum
        rw [← mul_div_assoc, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [R08_default_it_succ, e, R08_default_op_add, R08_default_op_const, hm]
      push_cast
      ring

/-! ### A concave sequence -/

private lemma R08_default_concave (a : ℕ → ℝ)
    (ha : ∀ t, a (t + 2) - a (t + 1) ≤ a (t + 1) - a t) (i j l : ℕ) (hij : i ≤ j) :
    ((j : ℝ) - i) * (a (j + l) - a j) ≤ l * (a j - a i) := by
  set d : ℕ → ℝ := fun k => a (k + 1) - a k with hd
  have hanti : Antitone d := antitone_nat_of_succ_le ha
  have htel : ∀ m n : ℕ, m ≤ n → ∑ k ∈ Finset.Ico m n, d k = a n - a m := by
    intro m n hmn
    rw [Finset.sum_Ico_eq_sub _ hmn]
    simp only [hd, Finset.sum_range_sub]
    ring
  have h1 : a (j + l) - a j ≤ l * d j := by
    rw [← htel j (j + l) (Nat.le_add_right _ _)]
    refine (Finset.sum_le_card_nsmul _ _ (d j) fun k hk =>
      hanti (Finset.mem_Ico.1 hk).1).trans ?_
    rw [Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
  have h2 : ((j : ℝ) - i) * d j ≤ a j - a i := by
    rw [← htel i j hij]
    refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ (d j) fun k hk =>
      hanti (Finset.mem_Ico.1 hk).2.le)
    rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hij]
  have h3 : (0 : ℝ) ≤ (j : ℝ) - i := sub_nonneg.2 (by exact_mod_cast hij)
  calc ((j : ℝ) - i) * (a (j + l) - a j) ≤ ((j : ℝ) - i) * (l * d j) :=
        mul_le_mul_of_nonneg_left h1 h3
    _ = l * (((j : ℝ) - i) * d j) := by ring
    _ ≤ l * (a j - a i) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-! ### The expected shortfall of the value -/

/-- The value over the time `l` falls short of `m - A` by at most `B(y)/A` in mean, by
following the stopping rule of L02. -/
private lemma R08_default_short {P : Measure Ω} [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ) (s m A N C2 K2 : ℝ) (l : ℕ) (hA : 0 < A)
    (hN : 0 < N) (hC2 : 0 ≤ C2)
    (hmh : ∀ y, Measurable (h s y)) (hmF : ∀ y, Measurable (Fl y))
    (CN : Ω → ℝ)
    (hF : ∀ᵐ ω ∂P, ∀ x : Z4, |Fl x ω| ≤ CN ω * Real.log (2 + ‖toE x‖ / N))
    (hCN : MemLp CN 2 P) (hK : ∫ ω, |CN ω| ^ 2 ∂P ≤ K2)
    (x0 : Z4) (σ : Ω → (ℕ → Z4) → ℕ) (hσm : Measurable (Function.uncurry σ))
    (hσs : ∀ ω, Sandpile.IsWalkStopping (σ ω)) (hσl : ∀ ω X, σ ω X ≤ l)
    (hσ : ∫⁻ p, ENNReal.ofReal (max (m - h s (p.1 (σ p.2 p.1)) p.2) 0 ^ 2)
      ∂jointLaw x0 P ≤ ENNReal.ofReal C2) :
    Integrable (fun ω => max (m - A - Sval (fun z => h s z ω + Fl z ω) l x0) 0) P ∧
      ∫ ω, max (m - A - Sval (fun z => h s z ω + Fl z ω) l x0) 0 ∂P
        ≤ (2 * C2 + 4 * K2 * (1 + (R08_default_sq x0 + l) / N ^ 2)) / A := by
  have : IsProbabilityMeasure (Sandpile.walkLaw 4 x0) :=
    inferInstanceAs (IsProbabilityMeasure (LatticeProb.siteWalkLaw 4 x0))
  set W := Sandpile.walkLaw 4 x0 with hW
  set G : Ω → (ℕ → Z4) → ℝ := fun ω X => max (m - h s (X (σ ω X)) ω) 0 ^ 2 with hG
  -- joint measurability
  have hhm : Measurable fun q : ℕ × ((ℕ → Z4) × Ω) => h s (q.2.1 q.1) q.2.2 := by
    refine measurable_from_prod_countable_right fun n => ?_
    have h1 : Measurable fun q : Z4 × Ω => h s q.1 q.2 :=
      measurable_from_prod_countable_right fun z => hmh z
    have h2 : Measurable fun y : (ℕ → Z4) × Ω => (y.1 n, y.2) :=
      ((measurable_pi_apply n).comp measurable_fst).prodMk measurable_snd
    exact h1.comp h2
  have hGm : Measurable fun p : (ℕ → Z4) × Ω => G p.2 p.1 := by
    have h1 : Measurable fun p : (ℕ → Z4) × Ω => σ p.2 p.1 :=
      hσm.comp (measurable_snd.prodMk measurable_fst)
    have h2 := hhm.comp (h1.prodMk measurable_id)
    exact ((measurable_const.sub h2).max measurable_const).pow_const 2
  have hGdep : ∀ ω, ∀ X Y : ℕ → Z4, (∀ i ≤ l, X i = Y i) → G ω X = G ω Y := by
    intro ω X Y hXY
    have e : σ ω Y = σ ω X :=
      hσs ω (σ ω X) X Y (fun i hi => hXY i (hi.trans (hσl ω X))) rfl
    simp only [hG]
    rw [e, hXY _ (hσl ω X)]
  have hGi : ∀ ω, Integrable (G ω) W := fun ω => shared_integrable_walk l x0 _ (hGdep ω)
  set Z : Ω → ℝ := fun ω => ∫ X, G ω X ∂W with hZ
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => integral_nonneg fun X => sq_nonneg _
  have hZm : AEStronglyMeasurable Z P :=
    (hGm.stronglyMeasurable.integral_prod_left' (μ := W)).aestronglyMeasurable
  have hZl : ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P ≤ ENNReal.ofReal C2 := by
    have e : ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P = ∫⁻ p, ENNReal.ofReal (G p.2 p.1) ∂(W.prod P) := by
      rw [lintegral_prod_symm _ hGm.ennreal_ofReal.aemeasurable]
      exact lintegral_congr fun ω => ofReal_integral_eq_lintegral_ofReal (hGi ω)
        (Eventually.of_forall fun X => sq_nonneg _)
    rw [e]
    exact hσ
  have hZi : Integrable Z P := by
    refine ⟨hZm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hZ0)]
    exact hZl.trans_lt ENNReal.ofReal_lt_top
  have hZint : ∫ ω, Z ω ∂P ≤ C2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hZ0) hZm]
    exact ENNReal.toReal_le_of_le_ofReal hC2 hZl
  -- the pointwise bound
  set q : ℝ := 1 + (R08_default_sq x0 + l) / N ^ 2 with hq
  have hq0 : 0 ≤ q := by
    have := R08_default_sq_nonneg x0
    positivity
  have hCN2 : Integrable (fun ω => CN ω ^ 2) P := hCN.integrable_sq
  have hbound : ∀ᵐ ω ∂P, max (m - A - Sval (fun z => h s z ω + Fl z ω) l x0) 0
      ≤ (2 * Z ω + 4 * CN ω ^ 2 * q) / A := by
    filter_upwards [hF] with ω hω
    set Y : Z4 → ℝ := fun z => h s z ω + Fl z ω with hY
    set τ := σ ω with hτ
    have hdepY : ∀ H : Z4 → ℝ, ∀ X X' : ℕ → Z4, (∀ i ≤ l, X i = X' i) →
        H (X (τ X)) = H (X' (τ X')) := by
      intro H X X' hXX
      have e : τ X' = τ X :=
        hσs ω (τ X) X X' (fun i hi => hXX i (hi.trans (hσl ω X))) rfl
      rw [e, hXX _ (hσl ω X)]
    have hi : ∀ H : Z4 → ℝ, Integrable (fun X => H (X (τ X))) W :=
      fun H => shared_integrable_walk l x0 _ (hdepY H)
    set g : (ℕ → Z4) → ℝ := fun X => m - Y (X (τ X)) with hg
    have hgi : Integrable g W := hi (fun z => m - Y z)
    have hg2i : Integrable (fun X => g X ^ 2) W := hi (fun z => (m - Y z) ^ 2)
    set e1 : ℝ := ∫ X, g X ∂W with he1
    have hS : m - Sval Y l x0 ≤ e1 := by
      have h1 := shared_le_sval Y l x0 τ (hσs ω) (hσl ω)
      have h2 : e1 = m - ∫ X, Y (X (τ X)) ∂W := by
        rw [he1, hg, integral_sub (integrable_const _) (hi Y), integral_const]
        simp
      rw [h2]
      linarith
    have hjensen : max (m - Sval Y l x0) 0 ^ 2 ≤ ∫ X, max (g X) 0 ^ 2 ∂W := by
      have hpi : Integrable (fun X => max (g X) 0) W := hi (fun z => max (m - Y z) 0)
      have hp2i : Integrable (fun X => max (g X) 0 ^ 2) W := hi (fun z => max (m - Y z) 0 ^ 2)
      set e2 : ℝ := ∫ X, max (g X) 0 ∂W with he2
      have h1 : max (m - Sval Y l x0) 0 ≤ e2 := by
        refine max_le (hS.trans ?_) (integral_nonneg fun X => le_max_right _ _)
        exact integral_mono hgi hpi fun X => le_max_left _ _
      have h2 : e2 ^ 2 ≤ ∫ X, max (g X) 0 ^ 2 ∂W := by
        have h0 : 0 ≤ ∫ X, (max (g X) 0 - e2) ^ 2 ∂W := integral_nonneg fun X => sq_nonneg _
        have e : (fun X => (max (g X) 0 - e2) ^ 2)
            = fun X => max (g X) 0 ^ 2 - 2 * e2 * max (g X) 0 + e2 ^ 2 := by
          funext X
          ring
        rw [e, integral_add (hp2i.sub' (hpi.const_mul _)) (integrable_const _),
          integral_sub hp2i (hpi.const_mul _), integral_const_mul, integral_const,
          ← he2] at h0
        simp only [probReal_univ, one_smul] at h0
        nlinarith
      exact (pow_le_pow_left₀ (le_max_right _ _) h1 2).trans h2
    have hsplit : ∫ X, max (g X) 0 ^ 2 ∂W ≤ 2 * Z ω + 4 * CN ω ^ 2 * q := by
      have hsqi : Integrable (fun X => R08_default_sq (X (τ X))) W := hi R08_default_sq
      have hsqle : ∫ X, R08_default_sq (X (τ X)) ∂W ≤ R08_default_sq x0 + l := by
        have h1 := shared_le_sval R08_default_sq l x0 τ (hσs ω) (hσl ω)
        rwa [R08_default_sq_sval] at h1
      have hpt : ∀ X, max (g X) 0 ^ 2 ≤ 2 * G ω X
          + (4 * CN ω ^ 2 + 4 * CN ω ^ 2 / N ^ 2 * R08_default_sq (X (τ X))) := by
        intro X
        set z := X (τ X) with hz
        set r : ℝ := ‖toE z‖ / N with hr
        have hr0 : 0 ≤ r := by positivity
        have hlog : Real.log (2 + r) ≤ 1 + r := by
          have := Real.log_le_sub_one_of_pos (x := 2 + r) (by linarith)
          linarith
        have hlog0 : 0 ≤ Real.log (2 + r) := Real.log_nonneg (by linarith)
        have hFz : |Fl z ω| ≤ |CN ω| * (1 + r) :=
          (hω z).trans (mul_le_mul (le_abs_self _) hlog hlog0 (abs_nonneg _))
        have hr2 : r ^ 2 = R08_default_sq z / N ^ 2 := by
          rw [hr, div_pow, R08_default_sq_toE]
        have h1 : max (g X) 0 ≤ max (m - h s z ω) 0 + |Fl z ω| := by
          refine max_le ?_ (add_nonneg (le_max_right _ _) (abs_nonneg _))
          have h2 := le_max_left (m - h s z ω) 0
          have h3 := neg_le_abs (Fl z ω)
          simp only [hg, hY, ← hz]
          linarith
        have h4 : Fl z ω ^ 2 ≤ CN ω ^ 2 * (2 + 2 * r ^ 2) := by
          have h5 := pow_le_pow_left₀ (abs_nonneg _) hFz 2
          rw [sq_abs, mul_pow, sq_abs] at h5
          refine h5.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
          nlinarith [sq_nonneg (1 - r)]
        have h6 := pow_le_pow_left₀ (le_max_right _ _) h1 2
        have h7 : (max (m - h s z ω) 0 + |Fl z ω|) ^ 2
            ≤ 2 * max (m - h s z ω) 0 ^ 2 + 2 * Fl z ω ^ 2 := by
          rw [← sq_abs (Fl z ω)]
          nlinarith [sq_nonneg (max (m - h s z ω) 0 - |Fl z ω|)]
        have h8 : 4 * CN ω ^ 2 / N ^ 2 * R08_default_sq z = 4 * CN ω ^ 2 * r ^ 2 := by
          rw [hr2]
          ring
        have h9 : G ω X = max (m - h s z ω) 0 ^ 2 := rfl
        rw [h8, h9]
        linarith
      have hr1 : Integrable (fun X => 4 * CN ω ^ 2 / N ^ 2 * R08_default_sq (X (τ X))) W :=
        hsqi.const_mul _
      have hr2 : Integrable (fun X => 4 * CN ω ^ 2
          + 4 * CN ω ^ 2 / N ^ 2 * R08_default_sq (X (τ X))) W := (integrable_const _).add hr1
      have hr3 : Integrable (fun X => 2 * G ω X) W := (hGi ω).const_mul _
      have h1 := integral_mono (μ := W) (hi (fun z => max (m - Y z) 0 ^ 2)) (hr3.add hr2) hpt
      simp only [Pi.add_apply] at h1
      rw [integral_add hr3 hr2, integral_add (integrable_const _) hr1, integral_const,
        integral_const_mul, integral_const_mul] at h1
      simp only [probReal_univ, one_smul] at h1
      have h2 := mul_le_mul_of_nonneg_left hsqle
        (show 0 ≤ 4 * CN ω ^ 2 / N ^ 2 by positivity)
      have h3 : 4 * CN ω ^ 2 * q
          = 4 * CN ω ^ 2 + 4 * CN ω ^ 2 / N ^ 2 * (R08_default_sq x0 + l) := by
        rw [hq]
        ring
      rw [h3]
      exact h1.trans (by simp only [hZ]; linarith)
    have ht := hjensen.trans hsplit
    have hfin : max (m - A - Sval Y l x0) 0 ≤ max (m - Sval Y l x0) 0 ^ 2 / A := by
      refine max_le ?_ (div_nonneg (sq_nonneg _) hA.le)
      rw [le_div_iff₀ hA]
      rcases le_total (m - A - Sval Y l x0) 0 with h0 | h0
      · exact (mul_nonpos_of_nonpos_of_nonneg h0 hA.le).trans (sq_nonneg _)
      · have h1 : m - Sval Y l x0 ≤ max (m - Sval Y l x0) 0 := le_max_left _ _
        nlinarith
    exact hfin.trans (div_le_div_of_nonneg_right ht hA.le)
  have hUi : Integrable (fun ω => (2 * Z ω + 4 * CN ω ^ 2 * q) / A) P :=
    ((hZi.const_mul _).add ((hCN2.const_mul _).mul_const _)).div_const _
  have hYm : ∀ z, Measurable fun ω => h s z ω + Fl z ω := fun z => (hmh z).add (hmF z)
  have hDm : Measurable fun ω => max (m - A - Sval (fun z => h s z ω + Fl z ω) l x0) 0 :=
    (measurable_const.sub (R08_default_meas (fun ω z => h s z ω + Fl z ω) hYm l x0)).max
      measurable_const
  have hDi : Integrable (fun ω => max (m - A - Sval (fun z => h s z ω + Fl z ω) l x0) 0) P := by
    refine hUi.mono' hDm.aestronglyMeasurable ?_
    filter_upwards [hbound] with ω hω
    rwa [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  refine ⟨hDi, (integral_mono_ae hDi hUi hbound).trans ?_⟩
  rw [integral_div, integral_add (hZi.const_mul _) ((hCN2.const_mul _).mul_const _),
    integral_const_mul, integral_mul_const, integral_const_mul]
  refine div_le_div_of_nonneg_right ?_ hA.le
  have h1 : ∫ ω, CN ω ^ 2 ∂P ≤ K2 := by
    simpa only [sq_abs] using hK
  have h2 := mul_le_mul_of_nonneg_right h1 hq0
  linarith

/-! ### The theorem -/

theorem R08_default_holds (h02 : L02_rule) (h03 : L03_moments) (h12 : S12_pinnedGrowthLattice)
    (h15 : S15_representation) : R08_default := by
  intro χ hχ T C0 ε hT hC0 hε
  obtain ⟨C3, h3a⟩ := h03 χ hχ T 1 hT one_pos
  obtain ⟨C3', h3b⟩ := h03 χ hχ (T / 2) 1 (by linarith) one_pos
  set K : ℝ := max (C3 + C3') 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  set δ : ℝ := ε * T / (8 * (K + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨C2, h2⟩ := h02 χ hχ δ hδ0
  obtain ⟨Cp, hCp⟩ := h12 χ hχ
  set B : ℝ := 2 * max C2 0 + 4 * max (Cp 2) 0 * (1 + C0 ^ 2 + T + δ) with hB
  have hB0 : 0 ≤ B := by
    have := le_max_right C2 0
    have := le_max_right (Cp 2) 0
    have : 0 ≤ 1 + C0 ^ 2 + T + δ := by positivity
    positivity
  refine ⟨max 1 (2 * B / ε), fun A hAA => ?_⟩
  have hA : 0 < A := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hAA)
  have hBA : B / A ≤ ε / 2 := by
    rw [div_le_iff₀ hA]
    have h1 := (le_max_right 1 (2 * B / ε)).trans hAA
    rw [div_le_iff₀ hε] at h1
    linarith
  have hbig : ∀ᶠ N : ℝ in atTop, 4 ≤ T * N ^ 2 :=
    ((tendsto_pow_atTop (two_ne_zero)).const_mul_atTop hT).eventually_ge_atTop 4
  filter_upwards [h2, h3a, h3b, hbig, eventually_ge_atTop (1 : ℝ)]
    with N hN2 hN3a hN3b hNbig hN1
  intro Ω _ P _ h Fl hin x hx j e
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN1
  set m : ℝ := mlat (Vsc χ N) with hm
  set l : ℕ := ⌊δ * N ^ 2⌋₊ with hl
  set s : ℝ := Vsc χ N with hs
  set Y : Ω → Z4 → ℝ := fun ω => YN χ N h Fl ω with hY
  have hYm : ∀ z, Measurable fun ω => Y ω z := fun z =>
    (hin.measurable_h s z).add (hin.measurable_F z)
  set D : Ω → Z4 → ℝ := fun ω y => max (m - A - Sval (Y ω) l y) 0 with hD
  -- the deterministic comparison
  have hcmp : ∀ ω, 0 ≤ e ω ∧ e ω ≤ (Sval (Y ω) (j + l) x - Sval (Y ω) j x)
      + R08_default_it j (D ω) x := by
    intro ω
    have h1 := R08_default_compare (Y ω) (D ω) (m - A) l (fun y => le_max_right _ _)
      (fun y => by
        have := le_max_left (m - A - Sval (Y ω) l y) 0
        simp only [hD]
        linarith) j x
    have e1 : e ω = Sval (fun y => max (Y ω y - (m - A)) 0) j x - A - (Sval (Y ω) j x - m) := by
      have e2 : (fun y => max (YN χ N h Fl ω y - mlat (Vsc χ N) + A) 0)
          = fun y => max (Y ω y - (m - A)) 0 := by
        funext y
        congr 1
        simp only [hY, hm, hs]
        ring
      show VNA χ N A h Fl ω j x - A - (Sval (YN χ N h Fl ω) j x - mlat (Vsc χ N)) = _
      unfold VNA
      rw [e2]
    constructor
    · rw [e1]
      linarith [h1.1]
    · rw [e1]
      linarith [h1.2]
  -- the shortfall
  have hshort : ∀ y : Z4, Integrable (fun ω => D ω y) P ∧
      ∫ ω, D ω y ∂P ≤ (2 * max C2 0 + 4 * max (Cp 2) 0 * (1 + (l : ℝ) / N ^ 2)) / A
        + 4 * max (Cp 2) 0 / N ^ 2 / A * R08_default_sq y := by
    intro y
    obtain ⟨σ, hσm, hσs, hσl, hσi⟩ := hN2 Ω P h Fl hin y
    obtain ⟨CN, hF, hmom⟩ := hCp N hN1 Ω P h Fl hin
    obtain ⟨hmem, hint⟩ := hmom 2 one_le_two
    have h1 := R08_default_short h Fl s m A N (max C2 0) (max (Cp 2) 0) l hA hN0
      (le_max_right _ _) (hin.measurable_h s) hin.measurable_F CN hF (by simpa using hmem)
      (hint.trans (le_max_left _ _)) y σ hσm hσs hσl
      (hσi.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    refine ⟨h1.1, h1.2.trans (le_of_eq ?_)⟩
    ring
  have hPD := R08_default_it_integral D (fun y => (hshort y).1) j x
  have hPDle : ∫ ω, R08_default_it j (D ω) x ∂P ≤ ε / 2 := by
    rw [hPD.2]
    refine (R08_default_it_mono j (fun y => (hshort y).2) x).trans ?_
    rw [R08_default_sq_it]
    refine le_trans (le_of_eq (show _ =
      (2 * max C2 0 + 4 * max (Cp 2) 0 * (1 + (R08_default_sq x + j + l) / N ^ 2)) / A
        by ring)) ?_
    refine le_trans (div_le_div_of_nonneg_right ?_ hA.le) hBA
    have hsqx : R08_default_sq x ≤ C0 ^ 2 * N ^ 2 := by
      rw [← R08_default_sq_toE, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    have hj : (j : ℝ) ≤ T * N ^ 2 := Nat.floor_le (by positivity)
    have hll : (l : ℝ) ≤ δ * N ^ 2 := Nat.floor_le (by positivity)
    have h1 : (R08_default_sq x + j + l) / N ^ 2 ≤ C0 ^ 2 + T + δ := by
      rw [div_le_iff₀ (by positivity), add_mul, add_mul]
      linarith
    have h2 := mul_le_mul_of_nonneg_left (add_le_add_right h1 1)
      (show 0 ≤ 4 * max (Cp 2) 0 by positivity)
    rw [hB]
    linarith only [h2]
  -- the mean odometer
  have hnu : 0 < nuStar := by unfold nuStar; positivity
  set γ : Measure ℝ := gaussianReal 0 (nuStar ^ 2).toNNReal with hγ
  have hlaw : massesLaw nuStar = Sandpile.centeredMassLaw 4 γ := rfl
  have hid : Integrable id γ := (memLp_id_gaussianReal 1).integrable le_rfl
  have hpos : Integrable (fun z => max z 0) γ := hid.pos_part
  have hmean : ∫ w, w ∂γ = 0 := integral_id_gaussianReal
  set a : ℕ → ℝ := fun t => Sandpile.meanOdometer (massesLaw nuStar) t with ha
  have hrep : ∀ i : ℕ, Integrable (fun ω => Sval (Y ω) i x - Y ω x) P ∧
      ∫ ω, (Sval (Y ω) i x - Y ω x) ∂P = a i := by
    intro i
    have h1 := (h15 χ hχ N hN1 Ω P h Fl hin nuStar hnu i).comp (measurable_pi_apply x)
    have e2 : ((fun f : Z4 → ℝ => f x) ∘ fun ω x => nuStar / nuStar
        * (Sval (YN χ N h Fl ω) i x - YN χ N h Fl ω x))
        = fun ω => Sval (Y ω) i x - Y ω x := by
      funext ω
      simp [hY, div_self hnu.ne']
    rw [e2] at h1
    have h2 : Integrable (fun σ : Z4 → ℝ => Sandpile.odometer σ i x) (massesLaw nuStar) := by
      rw [hlaw]
      exact Sandpile.Support.integrable_odometer γ hpos (by norm_num) i x
    refine ⟨h1.integrable_iff.1 h2, h1.integral_eq.symm.trans ?_⟩
    show ∫ σ, Sandpile.odometer σ i x ∂(massesLaw nuStar) = _
    rw [ha, hlaw]
    exact Sandpile.Support.integral_odometer_eq γ (by norm_num) i x
  have hdiff : Integrable (fun ω => Sval (Y ω) (j + l) x - Sval (Y ω) j x) P ∧
      ∫ ω, (Sval (Y ω) (j + l) x - Sval (Y ω) j x) ∂P = a (j + l) - a j := by
    have e2 : (fun ω => Sval (Y ω) (j + l) x - Sval (Y ω) j x)
        = fun ω => (Sval (Y ω) (j + l) x - Y ω x) - (Sval (Y ω) j x - Y ω x) := by
      funext ω
      ring
    rw [e2]
    exact ⟨(hrep _).1.sub (hrep _).1, by
      rw [integral_sub (hrep _).1 (hrep _).1, (hrep _).2, (hrep _).2]⟩
  have hale : a (j + l) - a j ≤ ε / 2 := by
    set i : ℕ := ⌊T / 2 * N ^ 2⌋₊ with hi
    have hi1 : (i : ℝ) ≤ T / 2 * N ^ 2 := Nat.floor_le (by positivity)
    have hj1 : T * N ^ 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hgap : T * N ^ 2 / 4 ≤ (j : ℝ) - i := by linarith
    have hij : i ≤ j := Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    have hconc := R08_default_concave a (fun t => by
      simp only [ha, hlaw]
      exact Sandpile.meanOdometer_concave (by norm_num) γ hid hmean hpos t) i j l hij
    have haa : a j - a i ≤ K := by
      have h1 := (abs_le.1 hN3a.2).2
      have h2 := (abs_le.1 hN3b.2).1
      refine le_trans ?_ (le_max_left _ _)
      simp only [ha] at h1 h2 ⊢
      change Sandpile.meanOdometer (massesLaw nuStar) j - m ≤ C3 at h1
      change -C3' ≤ Sandpile.meanOdometer (massesLaw nuStar) i - m at h2
      linarith
    have hll : (l : ℝ) ≤ δ * N ^ 2 := Nat.floor_le (by positivity)
    have h3 : ((j : ℝ) - i) * (a (j + l) - a j) ≤ δ * N ^ 2 * K :=
      hconc.trans ((mul_le_mul_of_nonneg_left haa (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hll hK0))
    have hgap0 : 0 < (j : ℝ) - i := lt_of_lt_of_le (by positivity) hgap
    have hδK : δ * K ≤ ε / 2 * (T / 4) := by
      have h4 : δ * (K + 1) = ε * T / 8 := by
        rw [hδ]
        field_simp
      calc δ * K ≤ δ * (K + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
        _ = ε / 2 * (T / 4) := by rw [h4]; ring
    have h5 : δ * N ^ 2 * K ≤ ((j : ℝ) - i) * (ε / 2) := by
      calc δ * N ^ 2 * K = δ * K * N ^ 2 := by ring
        _ ≤ ε / 2 * (T / 4) * N ^ 2 := mul_le_mul_of_nonneg_right hδK (sq_nonneg N)
        _ = T * N ^ 2 / 4 * (ε / 2) := by ring
        _ ≤ ((j : ℝ) - i) * (ε / 2) :=
          mul_le_mul_of_nonneg_right hgap (by linarith)
    exact le_of_mul_le_mul_left (h3.trans h5) hgap0
  -- conclusion
  have hUi : Integrable (fun ω => (Sval (Y ω) (j + l) x - Sval (Y ω) j x)
      + R08_default_it j (D ω) x) P := hdiff.1.add hPD.1
  have hem : Measurable e := by
    have h1 : ∀ z, Measurable fun ω => max (YN χ N h Fl ω z - mlat (Vsc χ N) + A) 0 :=
      fun z => (((hYm z).sub_const _).add_const _).max measurable_const
    exact ((R08_default_meas (fun ω y => max (YN χ N h Fl ω y - mlat (Vsc χ N) + A) 0)
      h1 j x).sub_const _).sub ((R08_default_meas Y hYm j x).sub_const _)
  have hei : Integrable e P := by
    refine hUi.mono' hem.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hcmp ω).1]
    exact (hcmp ω).2
  refine ⟨hei, Eventually.of_forall fun ω => (hcmp ω).1, ?_⟩
  refine (integral_mono hei hUi fun ω => (hcmp ω).2).trans ?_
  rw [integral_add hdiff.1 hPD.1, hdiff.2]
  linarith

end D4
