/-
The sums `D` and `C` over a finite set are finite.

The weights decay exponentially in the index, the reference fields grow at most linearly in it (a unit
change of the index adds the flow of one simple cycle of the torus and a constant), and the losses are
therefore bounded by a polynomial. The first part, on the kernels and the weights, is also used by the
bounds on the kernels and the tails.
-/
import FinalRotors.D4

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex MeasureTheory
open scoped ENNReal

/-- `D` and `C` are finite over a finite set. -/
def sumsFinite (Cu : ℝ) : Prop :=
  ∀ (q m : AlignedRotor.Z2), 0 < ‖toC q‖ → ∀ (T : TorusFields q m) (R : RotorFields T), UniformRefs Cu T R →
  ∀ (X : Sys) (Cst σ : ℝ), 0 < σ → 0 ≤ Cst → Cst * σ ^ 2 ≤ 1 / 2 →
  ∀ (s : Scale) (one : Bool) (lam θ : ℂ) (Ω : Set AlignedRotor.Z2), Ω.Finite →
    DsumOf T Cst σ s one lam θ (fun ζ x k ℓ => lossF T X lam ζ x k ℓ) Ω ≠ ⊤ ∧
    DsumOf T Cst σ s one lam θ (fun ζ x k ℓ => lossS T R X lam ζ x k ℓ) Ω ≠ ⊤ ∧
    CsumOf T Cst σ s one lam θ (fun ζ x a b => pairF T ζ x a.1 a.2 b.1 b.2) Ω ≠ ⊤ ∧
    CsumOf T Cst σ s one lam θ (fun ζ x a b => pairS T R ζ x a.1 a.2 b.1 b.2) Ω ≠ ⊤

namespace M0

/-! ### Exponentials and polynomials -/

/-- A square is beaten by any exponential. -/
theorem sq_le_exp {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 ≤ t) :
    (1 + t) ^ 2 ≤ Real.exp (2 * δ * t) / δ ^ 2 := by
  have h1 : δ * (1 + t) ≤ Real.exp (δ * t) := by
    have := Real.add_one_le_exp (δ * t)
    nlinarith
  have h2 : (δ * (1 + t)) ^ 2 ≤ Real.exp (δ * t) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h3 : Real.exp (δ * t) ^ 2 = Real.exp (2 * δ * t) := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-! ### The one-dimensional kernel -/

/-- The unnormalised factor of the kernel. -/
noncomputable def bump (s t : ℝ) : ℝ := Real.exp (-Real.sqrt (1 + (t / s) ^ 2))

theorem bump_pos (s t : ℝ) : 0 < bump s t := Real.exp_pos _

theorem continuous_bump (s : ℝ) : Continuous (bump s) := by
  unfold bump; fun_prop

theorem bump_neg (s t : ℝ) : bump s (-t) = bump s t := by
  unfold bump; rw [neg_div, neg_sq]

theorem bump_le (s t : ℝ) : bump s t ≤ Real.exp (-(|t| / s)) := by
  unfold bump
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, div_pow, sq_abs]
  linarith

theorem le_bump {s : ℝ} (hs : 0 < s) (t : ℝ) : Real.exp (-(1 + |t| / s)) ≤ bump s t := by
  unfold bump
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  have h0 : 0 ≤ |t| / s := div_nonneg (abs_nonneg t) hs.le
  rw [Real.sqrt_le_left (by linarith)]
  have h1 : (t / s) ^ 2 = (|t| / s) ^ 2 := by rw [div_pow, div_pow, sq_abs]
  rw [h1]
  nlinarith

theorem integrable_exp_neg_abs {b : ℝ} (hb : 0 < b) : Integrable (fun t : ℝ => Real.exp (-(b * |t|))) := by
  set δ : ℝ := min 1 (b / 2) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδb : 2 * δ ≤ b := by
    have := min_le_right 1 (b / 2)
    rw [← hδdef] at this
    linarith
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (1 / δ ^ 2))
    (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 := sq_le_exp hδ hδ1 (abs_nonneg t)
  have h2 : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
    nlinarith [sq_abs t, abs_nonneg t]
  have h3 : Real.exp (2 * δ * |t|) ≤ Real.exp (b * |t|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hδb (abs_nonneg t))
  have h4 : 1 + t ^ 2 ≤ Real.exp (b * |t|) / δ ^ 2 :=
    h2.trans (h1.trans (div_le_div_of_nonneg_right h3 (by positivity)))
  have h5 : 0 < 1 + t ^ 2 := by positivity
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ h5, inv_mul_le_iff₀ (Real.exp_pos _), mul_one_div]
  exact h4

theorem integrable_bump {s : ℝ} (hs : 0 < s) : Integrable (bump s) := by
  refine Integrable.mono' (integrable_exp_neg_abs (inv_pos.mpr hs))
    (continuous_bump s).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (bump_pos s t).le, inv_mul_eq_div]
  exact bump_le s t

theorem integral_bump_pos {s : ℝ} (hs : 0 < s) : 0 < ∫ t, bump s t :=
  integral_pos_of_integrable_nonneg_nonzero (x := 0) (continuous_bump s) (integrable_bump hs)
    (fun t => (bump_pos s t).le) (bump_pos s 0).ne'

theorem kern1_eq (s t : ℝ) : kern1 s t = bump s t / ∫ t', bump s t' := rfl

theorem kern1_pos {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 < kern1 s t :=
  div_pos (bump_pos s t) (integral_bump_pos hs)

/-- The kernel keeps a finite exponential moment for exponents up to half its rate. -/
theorem integrable_exp_mul_kern1 {s c : ℝ} (hs : 0 < s) (hcs : c ≤ 1 / (2 * s)) :
    Integrable (fun t => Real.exp (c * |t|) * kern1 s t) := by
  have hb : 0 < 1 / (2 * s) := by positivity
  refine Integrable.mono' ((integrable_exp_neg_abs hb).div_const (∫ t', bump s t')) ?_
    (Filter.Eventually.of_forall fun t => ?_)
  · have : Continuous fun t => Real.exp (c * |t|) * kern1 s t := by
      simp only [kern1_eq]
      have := continuous_bump s
      fun_prop
    exact this.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (kern1_pos hs t).le), kern1_eq,
      ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (integral_bump_pos hs).le
    refine (mul_le_mul_of_nonneg_left (bump_le s t) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : c * |t| ≤ 1 / (2 * s) * |t| := mul_le_mul_of_nonneg_right hcs (abs_nonneg t)
    have h2 : |t| / s = 1 / (2 * s) * |t| + 1 / (2 * s) * |t| := by
      field_simp
      ring
    linarith

/-! ### The kernel in the plane -/

/-- The exponential weight in the plane. -/
noncomputable def ew (c : ℝ) (u : ℂ) : ℝ := Real.exp (c * |u.re|) * Real.exp (c * |u.im|)

theorem integrable_re_im {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun u : ℂ => f u.re * g u.im) :=
  (volume_preserving_equiv_real_prod.integrable_comp_emb
    measurableEquivRealProd.measurableEmbedding).mpr (hf.mul_prod hg)

theorem integrable_ew_kern0 {s c : ℝ} (hs : 0 < s) (hcs : c ≤ 1 / (2 * s)) :
    Integrable (fun u => ew c u * kern0 s u) := by
  have h := integrable_exp_mul_kern1 hs hcs
  refine (integrable_re_im h h).congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [ew, kern0]
  ring

/-- Every one of the three kernels has a finite exponential moment. -/
theorem exists_moment (Cst σ : ℝ) (hσ : 0 < σ) (s : Scale) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun u => ew c u * |kern Cst σ s u|) := by
  have h32 : (0 : ℝ) < 32 := by norm_num
  refine ⟨1 / (2 * (σ + 32)), by positivity, ?_⟩
  have key : ∀ t : ℝ, 0 < t → t ≤ σ + 32 →
      Integrable (fun u => ew (1 / (2 * (σ + 32))) u * kern0 t u) := fun t ht htle =>
    integrable_ew_kern0 ht (one_div_le_one_div_of_le (by positivity) (by linarith))
  have habs : ∀ f : ℂ → ℝ, Integrable (fun u => ew (1 / (2 * (σ + 32))) u * f u) →
      Integrable (fun u => ew (1 / (2 * (σ + 32))) u * |f u|) := fun f hf => by
    refine hf.abs.congr (Filter.Eventually.of_forall fun u => ?_)
    have : 0 ≤ ew (1 / (2 * (σ + 32))) u := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    simp only [abs_mul, abs_of_nonneg this]
  apply habs
  cases s with
  | sharp =>
    refine (((key σ hσ (by linarith)).const_mul (1 - Cst * σ ^ 2)).add
      ((key 1 one_pos (by linarith)).const_mul (Cst * σ ^ 2))).congr
      (Filter.Eventually.of_forall fun u => ?_)
    simp only [kern, Pi.add_apply]
    ring
  | one => exact key 1 one_pos (by linarith)
  | thirtytwo => exact key 32 h32 (by linarith)

/-! ### The unsmoothed rule -/

/-- The unsmoothed rule takes values in `[0, 1]`, and where it does not vanish the pair is compatible and
`k` is within one of the point in each coordinate. -/
theorem w0_facts (one : Bool) (y : ℂ) (k ℓ : Z2) :
    0 ≤ w0 one y k ℓ ∧ w0 one y k ℓ ≤ 1 ∧
      (w0 one y k ℓ ≠ 0 → Compatible k ℓ ∧ |y.re - k 0| ≤ 1 ∧ |y.im - k 1| ≤ 1) := by
  set y' : Fin 2 → ℝ := ![y.re, y.im] with hy'
  have fin : ∀ f : Fin 2 → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) → 0 ≤ ∏ i, f i ∧ ∏ i, f i ≤ 1 := fun f hf =>
    ⟨Finset.prod_nonneg fun i _ => (hf i).1,
      Finset.prod_le_one (fun i _ => (hf i).1) fun i _ => (hf i).2⟩
  have nz : ∀ f : Fin 2 → ℝ, ∏ i, f i ≠ 0 → ∀ i, f i ≠ 0 := fun f h i =>
    Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _)
  have re_eq : y' 0 = y.re := rfl
  have im_eq : y' 1 = y.im := rfl
  unfold w0
  simp only [← hy']
  cases one with
  | true =>
    simp only [if_true]
    split_ifs with hk
    case neg => exact ⟨le_rfl, zero_le_one, fun h => absurd rfl h⟩
    have hb : ∀ i, |y' i - k i| ≤ 1 / 2 := fun i => by
      rw [hk i]; exact abs_sub_round (y' i)
    have hf : ∀ i : Fin 2,
        (0 ≤ if ℓ i = k i then y' i - k i + 1 / 2 else if ℓ i = k i - 1 then 1 / 2 - (y' i - k i) else 0) ∧
          (if ℓ i = k i then y' i - k i + 1 / 2 else if ℓ i = k i - 1 then 1 / 2 - (y' i - k i) else 0) ≤ 1 := by
      intro i
      have := abs_le.mp (hb i)
      split_ifs <;> constructor <;> linarith
    refine ⟨(fin _ hf).1, (fin _ hf).2, fun h => ⟨fun i => ?_, ?_, ?_⟩⟩
    · have hi := nz _ h i
      split_ifs at hi with h1 h2
      · left; omega
      · right; omega
      · exact absurd rfl hi
    · rw [← re_eq]; exact (hb 0).trans (by norm_num)
    · rw [← im_eq]; exact (hb 1).trans (by norm_num)
  | false =>
    simp only [Bool.false_eq_true, if_false]
    split_ifs with hl
    case neg => exact ⟨le_rfl, zero_le_one, fun h => absurd rfl h⟩
    have hb : ∀ i, 0 ≤ y' i - ℓ i ∧ y' i - ℓ i ≤ 1 := fun i => by
      rw [hl i]
      exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (y' i)]⟩
    have hf : ∀ i : Fin 2,
        (0 ≤ if k i = ℓ i + 1 then y' i - ℓ i else if k i = ℓ i then 1 - (y' i - ℓ i) else 0) ∧
          (if k i = ℓ i + 1 then y' i - ℓ i else if k i = ℓ i then 1 - (y' i - ℓ i) else 0) ≤ 1 := by
      intro i
      have := hb i
      split_ifs <;> constructor <;> linarith
    have hc : (∀ i, (if k i = ℓ i + 1 then y' i - ℓ i else if k i = ℓ i then 1 - (y' i - ℓ i) else 0) ≠ 0) →
        ∀ i, (ℓ i - k i = 0 ∨ ℓ i - k i = -1) ∧ |y' i - k i| ≤ 1 := by
      intro h i
      have hi := h i
      have := hb i
      split_ifs at hi with h1 h2
      · refine ⟨Or.inr (by omega), abs_le.mpr ?_⟩
        have e : (k i : ℝ) = ℓ i + 1 := by exact_mod_cast h1
        constructor <;> linarith
      · refine ⟨Or.inl (by omega), abs_le.mpr ?_⟩
        have e : (k i : ℝ) = ℓ i := by exact_mod_cast h2
        constructor <;> linarith
      · exact absurd rfl hi
    refine ⟨(fin _ hf).1, (fin _ hf).2, fun h => ?_⟩
    have h' := hc (nz _ h)
    exact ⟨fun i => (h' i).1, re_eq ▸ (h' 0).2, im_eq ▸ (h' 1).2⟩

/-! ### The weights -/

/-- The size of a label. -/
noncomputable def nl (k : Z2) : ℝ := |(k 0 : ℝ)| + |(k 1 : ℝ)|

theorem nl_nonneg (k : Z2) : 0 ≤ nl k := add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem wt_eq_zero (Cst σ : ℝ) (s : Scale) (one : Bool) (ζ : ℂ) {k ℓ : Z2} (h : ¬ Compatible k ℓ) :
    wt_a Cst σ s one ζ k ℓ = 0 := by
  have h0 : ∀ y, w0 one y k ℓ = 0 := fun y => by
    by_contra hne
    exact h ((w0_facts one y k ℓ).2.2 hne).1
  simp only [wt_a, h0, zero_mul, integral_zero]

/-- The weights decay exponentially in the label. -/
theorem wt_decay (Cst σ : ℝ) (hσ : 0 < σ) (s : Scale) (one : Bool) (ζ : ℂ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ k ℓ : Z2, |wt_a Cst σ s one ζ k ℓ| ≤ C * Real.exp (-(c * nl k)) := by
  obtain ⟨c, hc, hm⟩ := exists_moment Cst σ hσ s
  set M : ℝ := ∫ u, ew c u * |kern Cst σ s u| with hM
  set A : ℝ := Real.exp (c * (|ζ.re| + 1 + (|ζ.im| + 1))) with hA
  have hM0 : 0 ≤ M := integral_nonneg fun u =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (abs_nonneg _)
  refine ⟨c, A * M, hc, mul_nonneg (Real.exp_pos _).le hM0, fun k ℓ => ?_⟩
  have pt : ∀ u : ℂ, ‖w0 one (ζ - u) k ℓ * kern Cst σ s u‖
      ≤ A * Real.exp (-(c * nl k)) * (ew c u * |kern Cst σ s u|) := by
    intro u
    obtain ⟨hw0, hw1, hsupp⟩ := w0_facts one (ζ - u) k ℓ
    rw [norm_mul, Real.norm_of_nonneg hw0, Real.norm_eq_abs, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    by_cases hz : w0 one (ζ - u) k ℓ = 0
    · rw [hz]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    obtain ⟨_, h1, h2⟩ := hsupp hz
    refine hw1.trans ?_
    have key : ∀ (a b j : ℝ), |(a - b) - j| ≤ 1 → |j| ≤ |a| + 1 + |b| := by
      intro a b j h
      have h' := abs_le.mp h
      rw [abs_le]
      constructor <;> linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b, h'.1, h'.2]
    have k0 := key ζ.re u.re (k 0) (by simpa using h1)
    have k1 := key ζ.im u.im (k 1) (by simpa using h2)
    rw [hA, ew, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.one_le_exp
    have : c * nl k ≤ c * ((|ζ.re| + 1 + |u.re|) + (|ζ.im| + 1 + |u.im|)) :=
      mul_le_mul_of_nonneg_left (add_le_add k0 k1) hc.le
    nlinarith
  have := norm_integral_le_of_norm_le (hm.const_mul (A * Real.exp (-(c * nl k))))
    (Filter.Eventually.of_forall pt)
  rw [Real.norm_eq_abs, integral_const_mul, ← hM] at this
  unfold wt_a
  linarith

/-! ### Linear growth of the reference fields -/

/-- A function on `ℤ²` with bounded unit increments grows at most linearly. -/
theorem lin_growth (f : Z2 → ℝ) (D : ℝ) (h : ∀ k j, |f (k + unitStep j) - f k| ≤ D) (k : Z2) :
    |f k - f 0| ≤ D * nl k := by
  have line : ∀ g : ℤ → ℝ, (∀ n, |g (n + 1) - g n| ≤ D) → ∀ n : ℤ, |g n - g 0| ≤ D * |(n : ℝ)| := by
    intro g hg n
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih =>
      have h1 := hg i
      have h2 := abs_sub_le (g (i + 1)) (g i) (g 0)
      have e1 : |((i : ℤ) : ℝ)| = i := by simp
      have e2 : |(((i : ℤ) + 1 : ℤ) : ℝ)| = i + 1 := by
        push_cast; exact abs_of_nonneg (by positivity)
      rw [e2]; rw [e1] at ih
      linarith
    | pred i ih =>
      have h1 := hg (-(i : ℤ) - 1)
      rw [sub_add_cancel, abs_sub_comm] at h1
      have h2 := abs_sub_le (g (-(i : ℤ) - 1)) (g (-i)) (g 0)
      have e1 : |((-(i : ℤ) : ℤ) : ℝ)| = i := by
        push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
      have e2 : |((-(i : ℤ) - 1 : ℤ) : ℝ)| = i + 1 := by
        push_cast
        rw [abs_of_nonpos (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])]
        ring
      rw [e2]; rw [e1] at ih
      linarith
  have s0 : ∀ a b : ℤ, (![a, b] : Z2) + unitStep 0 = ![a + 1, b] := fun a b => by
    funext i; fin_cases i <;> simp [unitStep]
  have s1 : ∀ a b : ℤ, (![a, b] : Z2) + unitStep 1 = ![a, b + 1] := fun a b => by
    funext i; fin_cases i <;> simp [unitStep]
  have h0 := line (fun n => f ![n, k 1]) (fun n => by have := h ![n, k 1] 0; rwa [s0] at this) (k 0)
  have h1 := line (fun n => f ![0, n]) (fun n => by have := h ![0, n] 1; rwa [s1] at this) (k 1)
  have ek : (![k 0, k 1] : Z2) = k := by funext i; fin_cases i <;> rfl
  have e0 : (![0, 0] : Z2) = 0 := by funext i; fin_cases i <;> rfl
  rw [ek] at h0
  rw [e0] at h1
  have h2 := abs_sub_le (f k) (f ![0, k 1]) (f 0)
  unfold nl
  linarith

/-- The unit flow of a simple cycle is bounded. -/
theorem abs_flow_le {q h : Z2} (c : TorusCycle q h) (i : Fin 2) (y : Z2) : |c.flow i y| ≤ 2 := by
  have one : ∀ (S : ℕ → Set Z2), (∀ n, ∀ p ∈ S n, ∃ z, c.x n = p + mulG q z) →
      0 ≤ ∑ n ∈ Finset.range c.len, (S n).indicator (fun _ => (1 : ℝ)) y ∧
        ∑ n ∈ Finset.range c.len, (S n).indicator (fun _ => (1 : ℝ)) y ≤ 1 := by
    intro S hS
    refine ⟨Finset.sum_nonneg fun n _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _, ?_⟩
    by_cases hex : ∃ n < c.len, y ∈ S n
    · obtain ⟨n, hn, hy⟩ := hex
      rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
      · rw [Set.indicator_of_mem hy]
      · intro k hk hkn
        refine Set.indicator_of_notMem (fun hyk => hkn ?_) _
        obtain ⟨z, hz⟩ := hS k y hyk
        obtain ⟨w, hw⟩ := hS n y hy
        refine c.simple k n (Finset.mem_range.mp hk) hn ⟨z - w, ?_⟩
        have e : mulG q z = mulG q w + mulG q (z - w) := by
          funext j; fin_cases j <;> simp [mulG] <;> ring
        rw [hz, hw, e, add_assoc]
    · rw [Finset.sum_eq_zero fun n hn => Set.indicator_of_notMem
        (fun hy => hex ⟨n, Finset.mem_range.mp hn, hy⟩) _]
      exact zero_le_one
  have h1 := one (fun n => {p : Z2 | (∃ z, c.x n = p + mulG q z) ∧ c.d n = ![(0 : Fin 4), 1] i})
    fun n p hp => hp.1
  -- The second sum is over the heads of the steps: the index moves by one.
  have h2 : 0 ≤ ∑ n ∈ Finset.range c.len, Set.indicator
        {p : Z2 | (∃ z, c.x (n + 1) = p + mulG q z) ∧ c.d n = ![(2 : Fin 4), 3] i} (fun _ => (1 : ℝ)) y ∧
      ∑ n ∈ Finset.range c.len, Set.indicator
        {p : Z2 | (∃ z, c.x (n + 1) = p + mulG q z) ∧ c.d n = ![(2 : Fin 4), 3] i} (fun _ => (1 : ℝ)) y ≤ 1 := by
    refine ⟨Finset.sum_nonneg fun n _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _, ?_⟩
    by_cases hex : ∃ n < c.len, y ∈ {p : Z2 | (∃ z, c.x (n + 1) = p + mulG q z) ∧ c.d n = ![(2 : Fin 4), 3] i}
    · obtain ⟨n, hn, hy⟩ := hex
      rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
      · rw [Set.indicator_of_mem hy]
      · intro k hk hkn
        refine Set.indicator_of_notMem (fun hyk => hkn ?_) _
        have hk' := Finset.mem_range.mp hk
        obtain ⟨z, hz⟩ := hyk.1
        obtain ⟨w, hw⟩ := hy.1
        have e : mulG q z = mulG q w + mulG q (z - w) := by
          funext j; fin_cases j <;> simp [mulG] <;> ring
        have hx : c.x (k + 1) = c.x (n + 1) + mulG q (z - w) := by rw [hz, hw, e, add_assoc]
        -- reduce the indices `k + 1`, `n + 1` modulo the length
        have red : ∀ m < c.len, ∃ j < c.len, (j = m + 1 ∨ (j = 0 ∧ m + 1 = c.len)) ∧
            ∃ t, c.x (m + 1) = c.x j + mulG q t := by
          intro m hm
          by_cases hlt : m + 1 < c.len
          · refine ⟨m + 1, hlt, Or.inl rfl, 0, ?_⟩
            have : mulG q 0 = 0 := by funext j; fin_cases j <;> simp [mulG]
            rw [this, add_zero]
          · have hm1 : m + 1 = c.len := by omega
            refine ⟨0, c.pos, Or.inr ⟨rfl, hm1⟩, h, ?_⟩
            have := c.winding 0
            rw [zero_add] at this
            rw [hm1, this]
        obtain ⟨j, hj, hjk, t, ht⟩ := red k hk'
        obtain ⟨j', hj', hjn, t', ht'⟩ := red n hn
        have : j = j' := by
          refine c.simple j j' hj hj' ⟨t' + (z - w) - t, ?_⟩
          have e' : mulG q (t' + (z - w) - t) = mulG q t' + mulG q (z - w) - mulG q t := by
            funext i; fin_cases i <;> simp [mulG] <;> ring
          rw [e', ← add_sub_assoc, ← add_assoc, ← ht', ← hx, ht, add_sub_cancel_right]
        omega
    · rw [Finset.sum_eq_zero fun n hn => Set.indicator_of_notMem
        (fun hy => hex ⟨n, Finset.mem_range.mp hn, hy⟩) _]
      exact zero_le_one
  unfold TorusCycle.flow
  rw [Finset.sum_sub_distrib, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem abs_constField_le (z : ℂ) (i : Fin 2) (x : Z2) : |constField z i x| ≤ ‖z‖ := by
  unfold constField
  split_ifs
  · exact abs_re_le_norm z
  · exact abs_im_le_norm z

theorem norm_toC_le (k : Z2) : ‖toC k‖ ≤ nl k := norm_le_abs_re_add_abs_im (toC k)

variable {q m : Z2} (T : TorusFields q m)

/-- The reference current at a fixed edge grows linearly in its label. -/
theorem E0_growth (i : Fin 2) (y : Z2) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ k, |T.E0 k i y| ≤ A + B * nl k := by
  set D : ℝ := 2 + 1 / ‖toC q‖ with hD
  have hD0 : 0 ≤ D := by positivity
  have inc : ∀ k j, |T.E0 (k + unitStep j) i y - T.E0 k i y| ≤ D := by
    intro k j
    obtain ⟨cyc, hc⟩ := T.unit_E k j
    have e := hc i y
    have h1 := abs_flow_le cyc i y
    have h2 := abs_constField_le (-(toC (unitStep j)) / (starRingEnd ℂ) (toC q)) i y
    have h3 : ‖-(toC (unitStep j)) / (starRingEnd ℂ) (toC q)‖ ≤ 1 / ‖toC q‖ := by
      rw [norm_div, norm_neg, RCLike.norm_conj]
      refine div_le_div_of_nonneg_right ((norm_toC_le _).trans (le_of_eq ?_)) (norm_nonneg _)
      fin_cases j <;> simp [nl, unitStep]
    rw [abs_le] at h1 ⊢
    have h4 := abs_le.mp (h2.trans h3)
    constructor <;> linarith [h1.1, h1.2, h4.1, h4.2]
  refine ⟨|T.E0 0 i y|, D, abs_nonneg _, hD0, fun k => ?_⟩
  have := lin_growth (fun k => T.E0 k i y) D inc k
  have h2 := abs_sub_abs_le_abs_sub (T.E0 k i y) (T.E0 0 i y)
  linarith

/-- The reference potential gradient at a fixed edge grows linearly in its label. -/
theorem al0_growth (i : Fin 2) (y : Z2) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ ℓ, |T.al0 ℓ i y| ≤ A + B * nl ℓ := by
  set D : ℝ := 2 + 1 / ‖toC q‖ with hD
  have hD0 : 0 ≤ D := by positivity
  have inc : ∀ ℓ j, |T.al0 (ℓ + unitStep j) i y - T.al0 ℓ i y| ≤ D := by
    intro ℓ j
    obtain ⟨cyc, hc⟩ := T.unit_al ℓ j
    set w : ℂ := toC (unitStep j) / (starRingEnd ℂ) (toC q) with hw
    set G : Fin 2 → Z2 → ℝ := fun i x => T.al0 (ℓ + unitStep j) i x + constField w i x - T.al0 ℓ i x with hG
    have hGb : |G i y| ≤ 2 := by
      fin_cases i
      · have := hc 1 (y - unitStep 1)
        simp only [dualRot, one_ne_zero, if_false, sub_add_cancel] at this
        change |G 0 y| ≤ 2
        rw [this]
        exact abs_flow_le cyc _ _
      · have := hc 0 (y - unitStep 0)
        simp only [dualRot, if_true, sub_add_cancel] at this
        change |G 1 y| ≤ 2
        rw [← abs_neg, this]
        exact abs_flow_le cyc _ _
    have h2 := abs_constField_le w i y
    have h3 : ‖w‖ ≤ 1 / ‖toC q‖ := by
      rw [hw, norm_div, RCLike.norm_conj]
      refine div_le_div_of_nonneg_right ((norm_toC_le _).trans (le_of_eq ?_)) (norm_nonneg _)
      fin_cases j <;> simp [nl, unitStep]
    have h4 := abs_le.mp (h2.trans h3)
    have h5 := abs_le.mp hGb
    simp only [hG] at h5
    rw [abs_le]
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  refine ⟨|T.al0 0 i y|, D, abs_nonneg _, hD0, fun ℓ => ?_⟩
  have := lin_growth (fun ℓ => T.al0 ℓ i y) D inc ℓ
  have h2 := abs_sub_abs_le_abs_sub (T.al0 ℓ i y) (T.al0 0 i y)
  linarith

/-- `f` is at most linear in the size of the label. -/
def Lin (f : Z2 → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ k, |f k| ≤ C * (1 + nl k)

theorem lin_of_le {f : Z2 → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ∀ k, |f k| ≤ A + B * nl k) : Lin f :=
  ⟨A + B, add_nonneg hA hB, fun k => (h k).trans (by nlinarith [mul_nonneg hA (nl_nonneg k)])⟩

theorem lin_const (a : ℝ) : Lin fun _ => a :=
  lin_of_le (abs_nonneg a) le_rfl fun _ => by simp

theorem Lin.add {f g : Z2 → ℝ} (hf : Lin f) (hg : Lin g) : Lin fun k => f k + g k := by
  obtain ⟨C, hC, h1⟩ := hf
  obtain ⟨D, hD, h2⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, fun k => (abs_add_le _ _).trans ?_⟩
  linarith [h1 k, h2 k]

theorem Lin.neg {f : Z2 → ℝ} (hf : Lin f) : Lin fun k => -f k := by
  obtain ⟨C, hC, h⟩ := hf
  exact ⟨C, hC, fun k => by rw [abs_neg]; exact h k⟩

theorem Lin.sub {f g : Z2 → ℝ} (hf : Lin f) (hg : Lin g) : Lin fun k => f k - g k := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Lin.div_const {f : Z2 → ℝ} (hf : Lin f) (a : ℝ) : Lin fun k => f k / a := by
  obtain ⟨C, hC, h⟩ := hf
  refine ⟨C / |a|, div_nonneg hC (abs_nonneg a), fun k => ?_⟩
  rw [abs_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h k) (abs_nonneg a)

/-- A constant field whose value is affine in the label. -/
theorem lin_constField (a b d : ℂ) (i : Fin 2) (x : Z2) (f : Z2 → ℂ) (hf : ∀ k, f k = (a + b * toC k) / d) :
    Lin fun k => constField (f k) i x := by
  refine lin_of_le (A := ‖a‖ / ‖d‖) (B := ‖b‖ / ‖d‖) (by positivity) (by positivity) fun k => ?_
  refine (abs_constField_le _ _ _).trans ?_
  rw [hf, norm_div, div_mul_eq_mul_div, ← add_div]
  refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_toC_le k) (norm_nonneg _))

theorem lin_E (ζ : ℂ) (x : Z2) (d : Fin 4) : Lin fun k => stepVal (T.E ζ k) x d := by
  have h : ∀ (i : Fin 2) (y : Z2), Lin fun k => T.E ζ k i y := by
    intro i y
    obtain ⟨A, B, hA, hB, h⟩ := E0_growth T i y
    refine (lin_of_le hA hB h).add (lin_constField ζ (-1) ((starRingEnd ℂ) (toC q)) i y _ fun k => ?_)
    ring
  unfold stepVal
  split_ifs
  exacts [h 0 x, h 1 x, (h 0 _).neg, (h 1 _).neg]

theorem lin_al (ζ : ℂ) (x : Z2) (d : Fin 4) : Lin fun ℓ => stepVal (T.al ζ ℓ) x d := by
  have h : ∀ (i : Fin 2) (y : Z2), Lin fun ℓ => T.al ζ ℓ i y := by
    intro i y
    obtain ⟨A, B, hA, hB, h⟩ := al0_growth T i y
    refine (lin_of_le hA hB h).add (lin_constField (hhalf - ζ) 1 ((starRingEnd ℂ) (toC q)) i y _ fun ℓ => ?_)
    ring
  unfold stepVal
  split_ifs
  exacts [h 0 x, h 1 x, (h 0 _).neg, (h 1 _).neg]

theorem abs_pdir_le (d t : Fin 4) : |pdir d t| ≤ 1 := by
  unfold pdir
  have h : ((d - t : Fin 4).val : ℝ) ≤ 4 := by exact_mod_cast (d - t).isLt.le
  rw [abs_le]
  constructor <;> linarith [(Nat.cast_nonneg (d - t : Fin 4).val : (0 : ℝ) ≤ _)]

theorem lin_pdir (d : Fin 4) (t : Z2 → Fin 4) : Lin fun k => pdir d (t k) :=
  lin_of_le (A := 1) (B := 0) zero_le_one le_rfl fun k => by simpa using abs_pdir_le d (t k)

/-! ### Summing over pairs -/

theorem nl_le_of_compatible {k ℓ : Z2} (h : Compatible k ℓ) : nl ℓ ≤ nl k + 2 := by
  have h' : ∀ i, |(ℓ i : ℝ)| ≤ |(k i : ℝ)| + 1 := by
    intro i
    have : |ℓ i| ≤ |k i| + 1 := by
      rcases h i with h | h <;> rcases abs_cases (ℓ i) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
        rcases abs_cases (k i) with ⟨e2, _⟩ | ⟨e2, _⟩ <;> omega
    exact_mod_cast this
  unfold nl
  linarith [h' 0, h' 1]

theorem summable_exp_nl {c : ℝ} (hc : 0 < c) : Summable fun k : Z2 => Real.exp (-(c * nl k)) := by
  have nat : Summable fun n : ℕ => Real.exp (-(c * n)) := by
    refine (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hc)).congr fun n => ?_
    ring_nf
  have int : Summable fun n : ℤ => Real.exp (-(c * |(n : ℝ)|)) := by
    refine Summable.of_nat_of_neg (nat.congr fun n => ?_) (nat.congr fun n => ?_) <;> simp
  have prod := int.mul_of_nonneg int (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le
  refine ((finTwoArrowEquiv ℤ).summable_iff.mpr prod).congr fun k => ?_
  show Real.exp (-(c * |(k 0 : ℝ)|)) * Real.exp (-(c * |(k 1 : ℝ)|)) = Real.exp (-(c * nl k))
  rw [← Real.exp_add]
  unfold nl
  ring_nf

/-- Weights with exponential decay, times a polynomial of degree two in the label, are bounded by a
product of two summable sequences on compatible pairs. -/
theorem pair_bound {w : Z2 → Z2 → ℝ} {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hw : ∀ k ℓ, |w k ℓ| ≤ C * Real.exp (-(c * nl k))) (h0 : ∀ k ℓ, ¬ Compatible k ℓ → w k ℓ = 0) :
    ∃ g : Z2 → ℝ, (∀ k, 0 ≤ g k) ∧ Summable g ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ k ℓ, |w k ℓ| * (1 + nl k) ^ 2 ≤ M * (g k * g ℓ) := by
  set δ : ℝ := min 1 (c / 4) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδc : δ ≤ c / 4 := min_le_right _ _
  refine ⟨fun k => Real.exp (-(c / 4 * nl k)), fun _ => (Real.exp_pos _).le,
    summable_exp_nl (by linarith), C * Real.exp (c / 2) / δ ^ 2, by positivity, fun k ℓ => ?_⟩
  by_cases h : Compatible k ℓ
  swap
  · rw [h0 k ℓ h, abs_zero, zero_mul]
    positivity
  have h1 := sq_le_exp hδ hδ1 (nl_nonneg k)
  have h2 := mul_le_mul (hw k ℓ) h1 (sq_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)
  refine h2.trans ?_
  have h3 : Real.exp (-(c * nl k)) * Real.exp (2 * δ * nl k)
      ≤ Real.exp (c / 2) * (Real.exp (-(c / 4 * nl k)) * Real.exp (-(c / 4 * nl ℓ))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have a := mul_le_mul_of_nonneg_right hδc (nl_nonneg k)
    have b := mul_le_mul_of_nonneg_left (nl_le_of_compatible h) (by linarith : (0 : ℝ) ≤ c / 4)
    linarith
  calc C * Real.exp (-(c * nl k)) * (Real.exp (2 * δ * nl k) / δ ^ 2)
      = C * (Real.exp (-(c * nl k)) * Real.exp (2 * δ * nl k)) / δ ^ 2 := by ring
    _ ≤ C * (Real.exp (c / 2) * (Real.exp (-(c / 4 * nl k)) * Real.exp (-(c / 4 * nl ℓ)))) / δ ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC) (by positivity)
    _ = C * Real.exp (c / 2) / δ ^ 2 * (Real.exp (-(c / 4 * nl k)) * Real.exp (-(c / 4 * nl ℓ))) := by ring

theorem tsum_ofReal_ne_top_of_le {α : Type*} {f g : α → ℝ} (hg : Summable g) (h : ∀ a, f a ≤ g a) :
    ∑' a, ENNReal.ofReal (f a) ≠ ⊤ :=
  ne_top_of_le_ne_top hg.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun a => ENNReal.ofReal_le_ofReal (h a))

/-- A loss of degree two in `k` on compatible pairs gives a finite sum over a finite set. -/
theorem DsumOf_ne_top (Cst σ : ℝ) (hσ : 0 < σ) (s : Scale) (one : Bool) (lam θ : ℂ)
    (loss : ℂ → Z2 → Z2 → Z2 → ℝ) (Ω : Set Z2) (hΩ : Ω.Finite)
    (h : ∀ ζ x, ∃ L : ℝ, 0 ≤ L ∧ ∀ k ℓ, Compatible k ℓ → |loss ζ x k ℓ| ≤ L * (1 + nl k) ^ 2) :
    DsumOf T Cst σ s one lam θ loss Ω ≠ ⊤ := by
  have := hΩ.fintype
  unfold DsumOf
  rw [tsum_fintype]
  refine ENNReal.sum_ne_top.mpr fun x _ => ?_
  set ζ := zetaAt T lam θ x.1
  obtain ⟨c, C, hc, hC, hw⟩ := wt_decay Cst σ hσ s one ζ
  obtain ⟨g, g0, gs, M, hM, hb⟩ := pair_bound hc hC hw fun k ℓ => wt_eq_zero Cst σ s one ζ
  obtain ⟨L, hL, hl⟩ := h ζ x.1
  refine tsum_ofReal_ne_top_of_le ((gs.mul_of_nonneg gs g0 g0).mul_left (L * M)) fun a => ?_
  by_cases hk : Compatible a.1 a.2
  swap
  · rw [wt_eq_zero Cst σ s one ζ hk, zero_mul]
    exact mul_nonneg (mul_nonneg hL hM) (mul_nonneg (g0 _) (g0 _))
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (hl _ _ hk) (abs_nonneg _)).trans ?_
  have := mul_le_mul_of_nonneg_left (hb a.1 a.2) hL
  linarith

/-- The same for the sums over pairs of references. -/
theorem CsumOf_ne_top (Cst σ : ℝ) (hσ : 0 < σ) (s : Scale) (one : Bool) (lam θ : ℂ)
    (loss : ℂ → Z2 → Z2 × Z2 → Z2 × Z2 → ℝ) (Ω : Set Z2) (hΩ : Ω.Finite)
    (h : ∀ ζ x, ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : Z2 × Z2, Compatible a.1 a.2 → Compatible b.1 b.2 →
      |loss ζ x a b| ≤ L * ((1 + nl a.1) ^ 2 * (1 + nl b.1) ^ 2)) :
    CsumOf T Cst σ s one lam θ loss Ω ≠ ⊤ := by
  have := hΩ.fintype
  unfold CsumOf
  rw [tsum_fintype]
  refine ENNReal.sum_ne_top.mpr fun x _ => ?_
  set ζ := zetaAt T lam θ x.1
  obtain ⟨c, C, hc, hC, hw⟩ := wt_decay Cst σ hσ s one ζ
  obtain ⟨g, g0, gs, M, hM, hb⟩ := pair_bound hc hC hw fun k ℓ => wt_eq_zero Cst σ s one ζ
  obtain ⟨L, hL, hl⟩ := h ζ x.1
  have gg := gs.mul_of_nonneg gs g0 g0
  have gg0 : ∀ a : Z2 × Z2, 0 ≤ g a.1 * g a.2 := fun a => mul_nonneg (g0 _) (g0 _)
  refine tsum_ofReal_ne_top_of_le ((gg.mul_of_nonneg gg gg0 gg0).mul_left (L * M * M)) fun ab => ?_
  have rhs : 0 ≤ L * M * M * ((g ab.1.1 * g ab.1.2) * (g ab.2.1 * g ab.2.2)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hL hM) hM) (mul_nonneg (gg0 _) (gg0 _))
  by_cases ha : Compatible ab.1.1 ab.1.2
  swap
  · rw [wt_eq_zero Cst σ s one ζ ha, zero_mul, zero_mul, zero_div]
    exact rhs
  by_cases hb' : Compatible ab.2.1 ab.2.2
  swap
  · rw [wt_eq_zero Cst σ s one ζ hb', mul_zero, zero_mul, zero_div]
    exact rhs
  set u := wt_a Cst σ s one ζ ab.1.1 ab.1.2
  set v := wt_a Cst σ s one ζ ab.2.1 ab.2.2
  have h1 : u * v * loss ζ x.1 ab.1 ab.2 / 2 ≤ |u * v * loss ζ x.1 ab.1 ab.2| := by
    have := le_abs_self (u * v * loss ζ x.1 ab.1 ab.2)
    have := abs_nonneg (u * v * loss ζ x.1 ab.1 ab.2)
    linarith
  refine h1.trans ?_
  rw [abs_mul, abs_mul]
  refine (mul_le_mul_of_nonneg_left (hl _ _ ha hb') (by positivity)).trans ?_
  have h2 := mul_le_mul (hb ab.1.1 ab.1.2) (hb ab.2.1 ab.2.2)
    (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (mul_nonneg hM (gg0 _))
  have h3 := mul_le_mul_of_nonneg_left h2 hL
  calc |u| * |v| * (L * ((1 + nl ab.1.1) ^ 2 * (1 + nl ab.2.1) ^ 2))
      = L * (|u| * (1 + nl ab.1.1) ^ 2 * (|v| * (1 + nl ab.2.1) ^ 2)) := by ring
    _ ≤ L * (M * (g ab.1.1 * g ab.1.2) * (M * (g ab.2.1 * g ab.2.2))) := h3
    _ = L * M * M * ((g ab.1.1 * g ab.1.2) * (g ab.2.1 * g ab.2.2)) := by ring

/-! ### The four losses -/

/-- One linear factor in `k` and `ℓ` each, on compatible pairs. -/
theorem abs_le_of_lin {f g : Z2 → ℝ} (hf : Lin f) (hg : Lin g) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ k ℓ, |f k| ≤ L * (1 + nl k) ∧ |g ℓ| ≤ L * (1 + nl ℓ) := by
  obtain ⟨C, hC, h1⟩ := hf
  obtain ⟨D, hD, h2⟩ := hg
  refine ⟨max C D, le_max_of_le_left hC, fun k ℓ => ⟨?_, ?_⟩⟩
  · exact (h1 k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [nl_nonneg k]))
  · exact (h2 ℓ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [nl_nonneg ℓ]))

/-- A sum of four terms, each a product of a factor linear in `k` and a factor bounded by linear ones
in `k` and `ℓ`, is of degree two in `k`. -/
theorem sum_bound (f g h : Fin 4 → Z2 → ℝ) (hf : ∀ d, Lin (f d)) (hg : ∀ d, Lin (g d)) (hh : ∀ d, Lin (h d)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ k ℓ, Compatible k ℓ → |∑ d, f d k * (g d k + h d ℓ)| ≤ L * (1 + nl k) ^ 2 := by
  have each : ∀ d, ∃ L : ℝ, 0 ≤ L ∧ ∀ k ℓ, Compatible k ℓ → |f d k * (g d k + h d ℓ)| ≤ L * (1 + nl k) ^ 2 := by
    intro d
    obtain ⟨A, hA, a⟩ := hf d
    obtain ⟨B, hB, b⟩ := hg d
    obtain ⟨C, hC, c⟩ := hh d
    refine ⟨A * (B + 3 * C), mul_nonneg hA (by linarith), fun k ℓ hkl => ?_⟩
    have nk := nl_nonneg k
    have h1 : |g d k + h d ℓ| ≤ (B + 3 * C) * (1 + nl k) := by
      refine (abs_add_le _ _).trans ?_
      have h2 := c ℓ
      have h3 := mul_le_mul_of_nonneg_left (nl_le_of_compatible hkl) hC
      nlinarith [b k, mul_nonneg hC nk]
    rw [abs_mul]
    exact (mul_le_mul (a k) h1 (abs_nonneg _) (mul_nonneg hA (by linarith))).trans (le_of_eq (by ring))
  choose L hL h using each
  refine ⟨∑ d, L d, Finset.sum_nonneg fun d _ => hL d, fun k ℓ hkl => ?_⟩
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => h d k ℓ hkl)

/-- The same for two pairs. -/
theorem sum_bound_pair (f g : Fin 4 → (Z2 × Z2) → Z2 × Z2 → ℝ)
    (hf : ∀ d, ∃ A : ℝ, 0 ≤ A ∧ ∀ a b : Z2 × Z2, Compatible a.1 a.2 → Compatible b.1 b.2 →
      |f d a b| ≤ A * ((1 + nl a.1) * (1 + nl b.1)))
    (hg : ∀ d, ∃ A : ℝ, 0 ≤ A ∧ ∀ a b : Z2 × Z2, Compatible a.1 a.2 → Compatible b.1 b.2 →
      |g d a b| ≤ A * ((1 + nl a.1) * (1 + nl b.1))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : Z2 × Z2, Compatible a.1 a.2 → Compatible b.1 b.2 →
      |∑ d, f d a b * g d a b| ≤ L * ((1 + nl a.1) ^ 2 * (1 + nl b.1) ^ 2) := by
  choose A hA hf using hf
  choose B hB hg using hg
  refine ⟨∑ d, A d * B d, Finset.sum_nonneg fun d _ => mul_nonneg (hA d) (hB d), fun a b ha hb => ?_⟩
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  have n1 := nl_nonneg a.1
  have n2 := nl_nonneg b.1
  rw [abs_mul]
  exact (mul_le_mul (hf d a b ha hb) (hg d a b ha hb) (abs_nonneg _)
    (mul_nonneg (hA d) (mul_nonneg (by linarith) (by linarith)))).trans (le_of_eq (by ring))

/-- A difference of the same linear function at the two references. -/
theorem diff_bound {f : Z2 → ℝ} (hf : Lin f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k k' : Z2, |f k - f k'| ≤ A * ((1 + nl k) * (1 + nl k')) := by
  obtain ⟨C, hC, h⟩ := hf
  refine ⟨2 * C, by linarith, fun k k' => ?_⟩
  have a := nl_nonneg k
  have b := nl_nonneg k'
  have h1 := abs_sub (f k) (f k')
  have h2 : (1 + nl k) + (1 + nl k') ≤ 2 * ((1 + nl k) * (1 + nl k')) := by nlinarith [mul_nonneg a b]
  have h3 := mul_le_mul_of_nonneg_left h2 hC
  linarith [h k, h k']

/-- A difference of a linear function at the two partners of compatible pairs. -/
theorem diff_bound' {f : Z2 → ℝ} (hf : Lin f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ a b : Z2 × Z2, Compatible a.1 a.2 → Compatible b.1 b.2 →
      |f a.2 - f b.2| ≤ A * ((1 + nl a.1) * (1 + nl b.1)) := by
  obtain ⟨A, hA, h⟩ := diff_bound hf
  refine ⟨A * 9, by linarith, fun a b ha hb => (h a.2 b.2).trans ?_⟩
  have n1 := nl_nonneg a.1
  have n2 := nl_nonneg b.1
  have n3 := nl_nonneg b.2
  have h1 : 1 + nl a.2 ≤ 3 * (1 + nl a.1) := by linarith [nl_le_of_compatible ha]
  have h2 : 1 + nl b.2 ≤ 3 * (1 + nl b.1) := by linarith [nl_le_of_compatible hb]
  have h3 := mul_le_mul h1 h2 (by linarith) (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h3 hA
  linarith

end M0

open M0 in
theorem sumsFinite_holds (Cu : ℝ) : sumsFinite Cu := by
  intro q m _ T R _ X Cst σ hσ _ _ s one lam θ Ω hΩ
  have hE := fun ζ x d => lin_E T ζ x d
  have hal := fun ζ x d => lin_al T ζ x d
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine DsumOf_ne_top T Cst σ hσ s one lam θ _ Ω hΩ fun ζ x => ?_
    have hf : ∀ d, Lin fun k => stepVal X.E x d - Eref T lam ζ x k d := fun d =>
      (lin_const _).sub ((hE ζ x d).add (lin_const _))
    have hh : ∀ d, Lin fun ℓ => (stepVal X.η x d - stepVal X.E x d) - (stepVal (T.al ζ ℓ) x d - corr lam q m d) :=
      fun d => (lin_const _).sub ((hal ζ x d).sub (lin_const _))
    obtain ⟨L, hL, h⟩ := sum_bound _ (fun _ _ => 0) _ hf (fun _ => lin_const 0) (fun d => (hh d).div_const 2)
    refine ⟨L, hL, fun k ℓ hkl => ?_⟩
    unfold lossF
    rw [abs_neg]
    simpa only [zero_add] using h k ℓ hkl
  · refine DsumOf_ne_top T Cst σ hσ s one lam θ _ Ω hΩ fun ζ x => ?_
    have hr : ∀ d, Lin fun k => Eref T lam ζ x k d := fun d => (hE ζ x d).add (lin_const _)
    have hf : ∀ d, Lin fun k => stepVal X.E x d - Eref T lam ζ x k d := fun d => (lin_const _).sub (hr d)
    -- the stack loss depends on `ℓ` through a rotor only, which is bounded
    have each : ∀ d, ∃ L : ℝ, 0 ≤ L ∧ ∀ k ℓ, |(stepVal X.E x d - Eref T lam ζ x k d) *
        ((pdir d (X.arrow x) - stepVal X.E x d / 2) - (pdir d (R.Ta k ℓ x) - Eref T lam ζ x k d / 2))|
          ≤ L * (1 + nl k) ^ 2 := by
      intro d
      obtain ⟨A, hA, a⟩ := hf d
      obtain ⟨B, hB, b⟩ := ((lin_const (pdir d (X.arrow x) - stepVal X.E x d / 2)).add ((hr d).div_const 2))
      refine ⟨A * (B + 1), mul_nonneg hA (by linarith), fun k ℓ => ?_⟩
      have nk := nl_nonneg k
      have h1 : |(pdir d (X.arrow x) - stepVal X.E x d / 2) - (pdir d (R.Ta k ℓ x) - Eref T lam ζ x k d / 2)|
          ≤ (B + 1) * (1 + nl k) := by
        have h2 := abs_pdir_le d (R.Ta k ℓ x)
        have h3 := abs_sub (pdir d (X.arrow x) - stepVal X.E x d / 2 + Eref T lam ζ x k d / 2) (pdir d (R.Ta k ℓ x))
        have h4 : pdir d (X.arrow x) - stepVal X.E x d / 2 + Eref T lam ζ x k d / 2 - pdir d (R.Ta k ℓ x)
            = (pdir d (X.arrow x) - stepVal X.E x d / 2) - (pdir d (R.Ta k ℓ x) - Eref T lam ζ x k d / 2) := by
          ring
        rw [h4] at h3
        linarith [b k]
      rw [abs_mul]
      exact (mul_le_mul (a k) h1 (abs_nonneg _) (mul_nonneg hA (by linarith))).trans (le_of_eq (by ring))
    choose L hL h using each
    refine ⟨∑ d, L d, Finset.sum_nonneg fun d _ => hL d, fun k ℓ _ => ?_⟩
    unfold lossS
    rw [abs_neg, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => h d k ℓ)
  · refine CsumOf_ne_top T Cst σ hσ s one lam θ _ Ω hΩ fun ζ x => ?_
    have hf : ∀ d, ∃ A : ℝ, 0 ≤ A ∧ ∀ a b : Z2 × Z2, Compatible a.1 a.2 → Compatible b.1 b.2 →
        |stepVal (T.E ζ a.1) x d - stepVal (T.E ζ b.1) x d| ≤ A * ((1 + nl a.1) * (1 + nl b.1)) := fun d => by
      obtain ⟨A, hA, h⟩ := diff_bound (hE ζ x d)
      exact ⟨A, hA, fun a b _ _ => h a.1 b.1⟩
    have hg : ∀ d, ∃ A : ℝ, 0 ≤ A ∧ ∀ a b : Z2 × Z2, Compatible a.1 a.2 → Compatible b.1 b.2 →
        |(stepVal (T.al ζ a.2) x d - stepVal (T.al ζ b.2) x d) / 2| ≤ A * ((1 + nl a.1) * (1 + nl b.1)) :=
      fun d => by
        obtain ⟨A, hA, h⟩ := diff_bound' ((hal ζ x d).div_const 2)
        exact ⟨A, hA, fun a b ha hb => by rw [sub_div]; exact h a b ha hb⟩
    obtain ⟨L, hL, h⟩ := sum_bound_pair _ _ hf hg
    refine ⟨L, hL, fun a b ha hb => ?_⟩
    unfold pairF
    rw [abs_neg]
    exact h a b ha hb
  · refine CsumOf_ne_top T Cst σ hσ s one lam θ _ Ω hΩ fun ζ x => ?_
    have hf : ∀ d, ∃ A : ℝ, 0 ≤ A ∧ ∀ a b : Z2 × Z2, Compatible a.1 a.2 → Compatible b.1 b.2 →
        |stepVal (T.E ζ a.1) x d - stepVal (T.E ζ b.1) x d| ≤ A * ((1 + nl a.1) * (1 + nl b.1)) := fun d => by
      obtain ⟨A, hA, h⟩ := diff_bound (hE ζ x d)
      exact ⟨A, hA, fun a b _ _ => h a.1 b.1⟩
    have hg : ∀ d, ∃ A : ℝ, 0 ≤ A ∧ ∀ a b : Z2 × Z2, Compatible a.1 a.2 → Compatible b.1 b.2 →
        |(pdir d (R.Ta a.1 a.2 x) - stepVal (T.E ζ a.1) x d / 2)
          - (pdir d (R.Ta b.1 b.2 x) - stepVal (T.E ζ b.1) x d / 2)| ≤ A * ((1 + nl a.1) * (1 + nl b.1)) :=
      fun d => by
        obtain ⟨A, hA, h⟩ := diff_bound ((hE ζ x d).div_const 2)
        refine ⟨A + 2, by linarith, fun a b _ _ => ?_⟩
        have n1 := nl_nonneg a.1
        have n2 := nl_nonneg b.1
        have h1 := abs_pdir_le d (R.Ta a.1 a.2 x)
        have h2 := abs_pdir_le d (R.Ta b.1 b.2 x)
        have h3 := h a.1 b.1
        have h4 : (1 : ℝ) ≤ (1 + nl a.1) * (1 + nl b.1) := by nlinarith [mul_nonneg n1 n2]
        rw [abs_le] at h1 h2 h3 ⊢
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    obtain ⟨L, hL, h⟩ := sum_bound_pair _ _ hf hg
    refine ⟨L, hL, fun a b ha hb => ?_⟩
    unfold pairS
    rw [abs_neg]
    exact h a b ha hb

end FinalRotors

#print axioms FinalRotors.sumsFinite_holds
