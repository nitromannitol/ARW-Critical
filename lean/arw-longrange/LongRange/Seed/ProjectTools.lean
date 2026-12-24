import LongRange.Seed.ProjectPairNear

/-!
# Linearity of the operators at real parameters (lines 150-153)
-/

open MeasureTheory ArwMonotonicity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB
namespace ProjectAsm

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {P : G → ℝ} {δ s r p : ℝ}

lemma norm_two {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : ‖x‖ ≤ 2 := by
  rw [Real.norm_of_nonneg hx.1]
  linarith [hx.2]

/-- The sum over the children is bounded. -/
lemma norm_children {f : TState G h → ℝ} {B : ℝ} (hf : Bdd B f) (T : ℕ → TCell G) :
    ‖∑ j : Fin 2, if (j : ℕ) < ((T 1).kids : ℕ) then f (childState h T j) else 0‖ ≤ 2 * B := by
  have _ := ‹DecidableEq G›
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf fun _ => blank)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun j _ => ?_).trans_eq (by simp))
  split_ifs
  exacts [hf _, by simpa using hB]

lemma meanOp_bdd (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {f : TState G h → ℝ} {B : ℝ} (hf : Bdd B f) :
    Bdd (125 ^ (2 ^ h) * (2 * B)) (meanOp P s r p f) := fun t => by
  have := visits_norm (r := r) (p := p) hP hs (norm_two hr) (norm_two hp)
    (List.range' (2 ^ h) (2 ^ h)) (norm_children hf) t.tree
  rwa [List.length_range'] at this

lemma meanOp_lin (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {f g : TState G h → ℝ} {B : ℝ} (hf : Bdd B f) (hg : Bdd B g)
    (c : ℝ) (t : TState G h) :
    meanOp P s r p (fun x => c * f x + g x) t
      = c * meanOp P s r p f t + meanOp P s r p g t := by
  unfold meanOp
  rw [← visits_lin hP hs (norm_two hr) (norm_two hp) _ (norm_children hf) (norm_children hg)]
  refine congrArg (fun F => visits P s r p (List.range' (2 ^ h) (2 ^ h)) F t.tree)
    (funext fun T => ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rfl
  · simp

/-- The product over the two children. -/
noncomputable def prodF (f g : TState G h → ℝ) (T : ℕ → TCell G) : ℝ :=
  if ((T 1).kids : ℕ) = 2 then f (childState h T 0) * g (childState h T 1) else 0

lemma pairOp_eq (f g : TState G h → ℝ) (t : TState G h) :
    pairOp P s r p f g t
      = visits P s r p (List.range' (2 ^ h) (2 ^ h)) (prodF f g) t.tree := rfl

lemma norm_prodF {f g : TState G h → ℝ} {A B : ℝ} (hf : Bdd A f) (hg : Bdd B g)
    (T : ℕ → TCell G) : ‖prodF f g T‖ ≤ A * B := by
  have _ := ‹DecidableEq G›
  have hA : 0 ≤ A := (norm_nonneg _).trans (hf fun _ => blank)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hg fun _ => blank)
  unfold prodF
  split_ifs
  · rw [norm_mul]
    exact mul_le_mul (hf _) (hg _) (norm_nonneg _) hA
  · rw [norm_zero]
    positivity

/-- `B(c f, c f) = c² B(f, f)`. -/
lemma pairOp_smul (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {f : TState G h → ℝ} {A : ℝ} (hf : Bdd A f) (c : ℝ)
    (t : TState G h) :
    pairOp P s r p (fun x => c * f x) (fun x => c * f x) t = c ^ 2 * pairOp P s r p f f t := by
  have z : ∀ T : ℕ → TCell G, ‖(0 : ℝ)‖ ≤ A * A := fun _ => by
    rw [norm_zero]
    exact (norm_nonneg _).trans (norm_prodF hf hf fun _ => blank)
  have h1 := visits_lin (r := r) (p := p) hP hs (norm_two hr) (norm_two hp)
    (List.range' (2 ^ h) (2 ^ h)) (norm_prodF hf hf) z (c ^ 2) t.tree
  have h0 : visits P s r p (List.range' (2 ^ h) (2 ^ h)) (fun _ => (0 : ℝ)) t.tree = 0 := by
    have := visits_norm (r := r) (p := p) hP hs (norm_two hr) (norm_two hp)
      (List.range' (2 ^ h) (2 ^ h)) (g := fun _ => (0 : ℝ)) (M := 0) (fun _ => by simp) t.tree
    simpa using this
  rw [h0, add_zero] at h1
  rw [pairOp_eq, pairOp_eq, ← h1]
  refine congrArg (fun F => visits P s r p (List.range' (2 ^ h) (2 ^ h)) F t.tree)
    (funext fun T => ?_)
  unfold prodF
  split_ifs <;> ring

lemma pairOp_sub (h : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Set.Icc (0 : ℝ) 1,
        ∀ (f g : TState G h → ℝ) (A D : ℝ), Bdd A f → Bdd A g → Bdd D (fun x => f x - g x) →
          ∀ t, |pairOp P s r p f f t - pairOp P s r p g g t| ≤ C * A * D := by
  refine ⟨2 * 125 ^ (2 ^ h), by positivity, ?_⟩
  intro G _ _ P δ hP s hs r hr p hp f g A D hf hg hfg t
  have hA : 0 ≤ A := (norm_nonneg _).trans (hf fun _ => blank)
  have h1 := visits_lin (r := r) (p := p) hP hs (norm_two hr) (norm_two hp)
    (List.range' (2 ^ h) (2 ^ h)) (norm_prodF hg hg) (norm_prodF hf hf) (-1) t.tree
  have h2 : ∀ T : ℕ → TCell G, ‖-1 * prodF g g T + prodF f f T‖ ≤ 2 * A * D := by
    intro T
    have hD : 0 ≤ D := (norm_nonneg _).trans (hfg fun _ => blank)
    unfold prodF
    split_ifs
    · have e : -1 * (g (childState h T 0) * g (childState h T 1))
            + f (childState h T 0) * f (childState h T 1)
          = f (childState h T 0) * (f (childState h T 1) - g (childState h T 1))
            + (f (childState h T 0) - g (childState h T 0)) * g (childState h T 1) := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have a := mul_le_mul (hf (childState h T 0)) (hfg (childState h T 1)) (norm_nonneg _) hA
      have b := mul_le_mul (hfg (childState h T 0)) (hg (childState h T 1)) (norm_nonneg _) hD
      linarith
    · rw [mul_zero, add_zero, norm_zero]
      positivity
  have h3 := visits_norm (r := r) (p := p) hP hs (norm_two hr) (norm_two hp)
    (List.range' (2 ^ h) (2 ^ h)) h2 t.tree
  rw [h1, List.length_range', Real.norm_eq_abs] at h3
  rw [pairOp_eq, pairOp_eq]
  have e : ∀ a b : ℝ, a - b = -1 * b + a := fun a b => by ring
  rw [e]
  exact h3.trans_eq (by ring)

lemma summable_row {l f : TState G h → ℝ} (hl : Summable l) (hl0 : ∀ t, 0 ≤ l t) {B : ℝ}
    (hf : Bdd B f) : Summable fun t => l t * f t :=
  have _ := ‹AddCommGroup G›
  have _ := ‹DecidableEq G›
  Summable.of_norm_bounded (hl.mul_right B) fun t => by
    rw [norm_mul, Real.norm_of_nonneg (hl0 t)]
    exact mul_le_mul_of_nonneg_left (hf t) (hl0 t)

lemma rowSum_lin {l f g : TState G h → ℝ} (hl : Summable l) (hl0 : ∀ t, 0 ≤ l t) {B B' : ℝ}
    (hf : Bdd B f) (hg : Bdd B' g) (c : ℝ) :
    rowSum l (fun x => c * f x + g x) = c * rowSum l f + rowSum l g := by
  unfold rowSum
  rw [← tsum_mul_left,
    ← ((summable_row hl hl0 hf).mul_left c).tsum_add (summable_row hl hl0 hg)]
  exact tsum_congr fun t => by ring

/-- A row of total mass at most `L` moves a bounded function by at most `L` times its bound. -/
lemma abs_rowSum_le {l f : TState G h → ℝ} (hl : Summable l) (hl0 : ∀ t, 0 ≤ l t) {B : ℝ}
    (hf : Bdd B f) : |rowSum l f| ≤ rowSum l (fun _ => 1) * B := by
  have _ := ‹AddCommGroup G›
  have _ := ‹DecidableEq G›
  unfold rowSum
  have e : (∑' t : TState G h, l t * (1 : ℝ)) * B = ∑' t, l t * B := by
    simp only [mul_one, tsum_mul_right]
  rw [e, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (hl.mul_right B).hasSum fun t => ?_
  rw [norm_mul, Real.norm_of_nonneg (hl0 t)]
  exact mul_le_mul_of_nonneg_left (hf t) (hl0 t)

end ProjectAsm
end StageB
end ArwLongrange
