import LongRange.Seed.ProjectInvert

/-!
# The bounds on the sizes and on the two rows of the projection (lines 150-153)
-/

open MeasureTheory ArwMonotonicity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB
namespace ProjectAsm

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {l V q : TState G h → ℝ}
  {P : G → ℝ} {δ lam C₀ γ r p : ℝ}

/-- The total mass of the leading row. -/
lemma row_mass (hP : IsStepLaw P δ) (hs : sOf lam ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hh : 1 ≤ h)
    (H : IsSpec lam P r p C₀ δ γ V l) (hC₀ : 0 ≤ C₀) (d : δ ≤ 1)
    (b : 1 / 2 ≤ nu P (sOf lam) r p (Wfun (G := G) (h := h)))
    (f : TState G h → ℝ) (B : ℝ) (hf : Bdd B f) :
    |rowSum l f| ≤ (4 * 125 ^ (2 ^ h) + C₀) * B := by
  have one : Bdd 1 (fun _ : TState G h => (1 : ℝ)) := fun _ => by simp
  have b0 : 0 < nu P (sOf lam) r p (Wfun (G := G) (h := h)) := lt_of_lt_of_le (by norm_num) b
  refine (abs_rowSum_le H.l_summable H.l_nonneg hf).trans
    (mul_le_mul_of_nonneg_right ?_ ((norm_nonneg _).trans (hf fun _ => blank)))
  have h1 := H.l_near _ 1 one
  have h2 : ‖nu P (sOf lam) r p (fun _ : TState G h => (1 : ℝ))‖ ≤ 2 * 125 ^ (2 ^ h) * 1 :=
    rootMean_norm hP hs (norm_two hr) (norm_two hp) hh none one
  have h3 : nu P (sOf lam) r p (fun _ : TState G h => (1 : ℝ))
      / nu P (sOf lam) r p (Wfun (G := G) (h := h)) ≤ 4 * 125 ^ (2 ^ h) := by
    rw [div_le_iff₀ b0]
    refine (le_abs_self _).trans (h2.trans ?_)
    have := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 4 * 125 ^ (2 ^ h) by positivity)
    linarith only [this]
  have h4 := (abs_le.1 h1).2
  have h5 := mul_le_mul_of_nonneg_left d hC₀
  linarith only [h4, h5, h3]

/-- The arrival term and its row. -/
lemma row_E (hl : Summable l) (hl0 : ∀ t, 0 ≤ l t) {X : TState G h → ℝ} {z m N L η : ℝ}
    (WN : ∀ t : TState G h, (frontier t : ℝ) ≤ N) (N0 : 0 ≤ N) (z0 : 0 ≤ z) (zN : z * N ≤ 1)
    (m0 : 0 ≤ m) (hη : 0 ≤ η) (_hL : 0 ≤ L) (X0 : ∀ t, 0 ≤ X t) (X1 : ∀ t, X t ≤ 1)
    (Xm : ∀ t, X t + (1 - Real.exp (-(z * frontier t))) * (1 - X t) ≤ m)
    (row : ∀ (f : TState G h → ℝ) (B : ℝ), Bdd B f → |rowSum l f| ≤ L * B)
    (lW : |rowSum l (Wfun (G := G) (h := h)) - 1| ≤ η / 8)
    (a : L * N ^ 2 * z ≤ η / 8) (c : L * N * m ≤ η / 8) :
    Bdd (z * N) (fun t : TState G h => (1 - Real.exp (-(z * frontier t))) * (1 - X t)) ∧
      |rowSum l (fun t : TState G h => (1 - Real.exp (-(z * frontier t))) * (1 - X t)) - z|
        ≤ η / 2 * z := by
  set E : TState G h → ℝ := fun t => (1 - Real.exp (-(z * frontier t))) * (1 - X t) with hE
  have x0 : ∀ t : TState G h, 0 ≤ z * (frontier t : ℝ) := fun t => mul_nonneg z0 (by positivity)
  have xN : ∀ t : TState G h, z * (frontier t : ℝ) ≤ z * N := fun t =>
    mul_le_mul_of_nonneg_left (WN t) z0
  have e01 : ∀ t : TState G h, 0 ≤ 1 - Real.exp (-(z * frontier t)) ∧
      1 - Real.exp (-(z * frontier t)) ≤ z * frontier t := fun t => by
    have h1 := Real.add_one_le_exp (-(z * frontier t))
    have h2 := Real.exp_le_one_iff.2 (neg_nonpos.2 (x0 t))
    exact ⟨by linarith only [h2], by linarith only [h1]⟩
  have E0 : ∀ t, 0 ≤ E t := fun t =>
    mul_nonneg (e01 t).1 (by linarith only [X1 t])
  have Eb : Bdd (z * N) E := fun t => by
    rw [Real.norm_of_nonneg (E0 t)]
    exact (mul_le_of_le_one_right (e01 t).1 (by linarith only [X0 t])).trans
      ((e01 t).2.trans (xN t))
  refine ⟨Eb, ?_⟩
  have Wb : Bdd N (Wfun (𝕜 := ℝ) (G := G) (h := h)) := fun t =>
    (Real.norm_natCast _).trans_le (WN t)
  have d : Bdd (z * N * (z * N + m)) (fun t : TState G h => -z * Wfun t + E t) := fun t => by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := -(z * frontier t))
      (by rw [abs_neg, abs_of_nonneg (x0 t)]; exact (xN t).trans zN)
    have h2 : X t ≤ m := le_trans (le_add_of_nonneg_right (E0 t)) (Xm t)
    have h3 := mul_le_mul (e01 t).2 h2 (X0 t) (x0 t)
    have h4 := mul_nonneg (e01 t).1 (X0 t)
    have h5 : (z * frontier t) * (z * frontier t + m) ≤ z * N * (z * N + m) :=
      mul_le_mul (xN t) (add_le_add (xN t) le_rfl) (add_nonneg (x0 t) m0) (mul_nonneg z0 N0)
    have h6 := abs_le.1 h1
    have ew : (Wfun t : ℝ) = frontier t := rfl
    dsimp only
    rw [Real.norm_eq_abs, abs_le, ew]
    simp only [hE]
    constructor <;> nlinarith only [h2, h3, h4, h5, h6.1, h6.2, (e01 t).2, (e01 t).1, X0 t, x0 t]
  have h1 := row _ _ d
  rw [rowSum_lin hl hl0 Wb Eb (-z)] at h1
  have h2 : L * (z * N * (z * N + m)) ≤ η / 4 * z := by
    have := mul_le_mul_of_nonneg_left (add_le_add a c) z0
    linear_combination this
  have h3 : |z * (rowSum l (Wfun (G := G) (h := h)) - 1)| ≤ η / 8 * z := by
    rw [abs_mul, abs_of_nonneg z0, mul_comm]
    exact mul_le_mul_of_nonneg_right lW z0
  have h4 := abs_le.1 (h1.trans h2)
  have h5 := abs_le.1 h3
  have h6 := mul_nonneg hη z0
  exact abs_le.2 ⟨by linarith only [h4.1, h5.1, h6], by linarith only [h4.2, h5.2, h6]⟩

/-- The size of `q`, and of its distance to the leading direction. -/
lemma row_size {m v z Cp N C₁ C₂ : ℝ} (hC₁ : C₁ = 4 * C₀ * N + 2 * (N + C₀))
    (hC₂ : C₂ = 2 * C₀ * (N + 2 * Cp * C₁ ^ 2)) (hC₀ : 0 ≤ C₀) (hCp : 0 ≤ Cp) (N0 : 0 ≤ N)
    (z0 : 0 ≤ z) (z1 : z ≤ 1) (v0 : 0 ≤ v) (m0 : 0 ≤ m)
    (sup : ∀ K, (∀ t, q t ≤ K) → m ≤ K) (VN : ∀ t, V t ≤ N + C₀)
    (wb : ∀ t, |q t - v * V t| ≤ 2 * C₀ * (z * N + Cp * m * m)) (h4 : 4 * C₀ * Cp * m ≤ 1) :
    m ≤ C₁ * (z + v) ∧ ∀ t, |q t - v * V t| ≤ C₂ * (z + v ^ 2) := by
  have _ := ‹AddCommGroup G›
  have _ := ‹DecidableEq G›
  have C10 : 0 ≤ C₁ := by
    rw [hC₁]
    positivity
  have mC : m ≤ C₁ * (z + v) := by
    have h1 : m ≤ 2 * C₀ * (z * N + Cp * m * m) + v * (N + C₀) := sup _ fun t => by
      have h2 := (le_abs_self _).trans (wb t)
      have h3 := mul_le_mul_of_nonneg_left (VN t) v0
      linarith only [h2, h3]
    have h5 := mul_le_mul_of_nonneg_right h4 m0
    have h6 : 0 ≤ 4 * C₀ * N * v + 2 * (N + C₀) * z := by positivity
    rw [hC₁]
    linear_combination 2 * h1 + h5 + h6
  have msq : m * m ≤ 2 * C₁ ^ 2 * (z + v ^ 2) := by
    have h1 := mul_le_mul mC mC m0 (mul_nonneg C10 (add_nonneg z0 v0))
    have h2 : (z + v) * (z + v) ≤ 2 * (z + v ^ 2) := by
      have h3 := mul_le_mul_of_nonneg_left z1 z0
      nlinarith only [h3, sq_nonneg (z - v), sq_nonneg v]
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg C₁)
    linear_combination h1 + h3
  refine ⟨mC, fun t => (wb t).trans ?_⟩
  have h1 := mul_le_mul_of_nonneg_left msq (mul_nonneg (mul_nonneg zero_le_two hC₀) hCp)
  have h2 : 0 ≤ 2 * C₀ * N * v ^ 2 := by positivity
  rw [hC₂]
  linear_combination h1 + h2

/-- The pair operator on one bounded function, from its Lipschitz bound. -/
lemma pair_le {Cp A : ℝ} {f : TState G h → ℝ} (hP : IsStepLaw P δ)
    (hs : sOf lam ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (psub : ∀ (f g : TState G h → ℝ) (A D : ℝ), Bdd A f → Bdd A g → Bdd D (fun x => f x - g x) →
      ∀ t, |pairOp P (sOf lam) r p f f t - pairOp P (sOf lam) r p g g t| ≤ Cp * A * D)
    (hf : Bdd A f) (t : TState G h) : |pairOp P (sOf lam) r p f f t| ≤ Cp * A * A := by
  have zero : pairOp (h := h) P (sOf lam) r p (fun _ => 0) (fun _ => 0) t = 0 := by
    simpa using pairOp_smul hP hs hr hp hf 0 t
  have A0 : 0 ≤ A := (norm_nonneg _).trans (hf fun _ => blank)
  have := psub f (fun _ => 0) A A hf (fun _ => by simpa using A0) (fun x => by simpa using hf x) t
  rwa [zero, sub_zero] at this

/-- The row of the quadratic term. -/
lemma row_B {m v z Cp N L C₁ C₂ η η₂ : ℝ} (hP : IsStepLaw P δ)
    (hs : sOf lam ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (H : IsSpec lam P r p C₀ δ γ V l)
    (psub : ∀ (f g : TState G h → ℝ) (A D : ℝ), Bdd A f → Bdd A g → Bdd D (fun x => f x - g x) →
      ∀ t, |pairOp P (sOf lam) r p f f t - pairOp P (sOf lam) r p g g t| ≤ Cp * A * D)
    (hC₀ : 0 ≤ C₀) (hCp : 0 ≤ Cp) (N0 : 0 ≤ N) (L0 : 0 ≤ L) (hη : 0 ≤ η) (z0 : 0 ≤ z)
    (_z1 : z ≤ 1) (v0 : 0 ≤ v) (v1 : v ≤ 1) (m0 : 0 ≤ m) (δ0 : 0 ≤ δ) (C10 : 0 ≤ C₁)
    (Wb : Bdd N (Wfun (𝕜 := ℝ) (G := G) (h := h))) (qB : Bdd m q) (vm : v ≤ L * m)
    (wC : ∀ x, |q x - v * V x| ≤ C₂ * (z + v ^ 2)) (mC : m ≤ C₁ * (z + v))
    (row : ∀ (f : TState G h → ℝ) (B : ℝ), Bdd B f → |rowSum l f| ≤ L * B)
    (k1 : |nu (h := h) P (sOf lam) r p (pairOp P (sOf lam) r p Wfun Wfun)
      - sOf lam * (1 - sOf lam)| ≤ η₂)
    (b : 1 / 2 ≤ nu P (sOf lam) r p (Wfun (G := G) (h := h)))
    (k3 : |nu P (sOf lam) r p (Wfun (G := G) (h := h)) - 1| ≤ η₂) (k4 : η₂ ≤ η / 32)
    (_k9 : η₂ ≤ 1 / 2) (c5 : C₀ * δ * (Cp * N * N) ≤ η / 8)
    (a : L * Cp * (1 + L * N) * C₂ * m ≤ η / 8)
    (c : L * Cp * (1 + L * N) * C₀ * C₁ * δ ≤ η / 8) :
    |rowSum l (pairOp P (sOf lam) r p q q) - sOf lam * (1 - sOf lam) * v ^ 2|
      ≤ η / 2 * (z + v ^ 2) := by
  have zv : 0 ≤ z + v ^ 2 := add_nonneg z0 (sq_nonneg v)
  have b0 : 0 < nu P (sOf lam) r p (Wfun (G := G) (h := h)) := lt_of_lt_of_le (by norm_num) b
  set s := sOf lam
  set B := pairOp (h := h) P s r p q q with hB
  have BB : Bdd (Cp * m * m) B := pair_le hP hs hr hp psub qB
  set W : TState G h → ℝ := Wfun with hW
  set BW := pairOp (h := h) P s r p W W with hBW
  have BWb : Bdd (Cp * N * N) BW := pair_le hP hs hr hp psub Wb
  have near : ∀ t, |B t - v ^ 2 * BW t|
      ≤ Cp * ((1 + L * N) * m) * (C₂ * (z + v ^ 2) + v * (C₀ * δ)) := fun t => by
    have A1 : m ≤ (1 + L * N) * m :=
      le_mul_of_one_le_left m0 (le_add_of_nonneg_right (mul_nonneg L0 N0))
    have F : Bdd ((1 + L * N) * m) (fun x => v * W x) := fun x => by
      rw [norm_mul, Real.norm_of_nonneg v0]
      refine (mul_le_mul vm (Wb x) (norm_nonneg _) (mul_nonneg L0 m0)).trans ?_
      linear_combination m0
    have D : Bdd (C₂ * (z + v ^ 2) + v * (C₀ * δ)) (fun x => q x - v * W x) := fun x => by
      have e : q x - v * W x = (q x - v * V x) + v * (V x - W x) := by ring
      dsimp only
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add (wC x) ?_)
      rw [norm_mul, Real.norm_of_nonneg v0]
      exact mul_le_mul_of_nonneg_left (H.V_near x) v0
    have := psub q (fun x => v * W x) _ _ (fun x => (qB x).trans A1) F D t
    rwa [pairOp_smul hP hs hr hp Wb] at this
  have d : Bdd (Cp * ((1 + L * N) * m) * (C₂ * (z + v ^ 2) + v * (C₀ * δ)))
      (fun t => -v ^ 2 * BW t + B t) := fun t => by
    dsimp only
    rw [Real.norm_eq_abs, neg_mul, neg_add_eq_sub]
    exact near t
  have h1 := row _ _ d
  rw [rowSum_lin H.l_summable H.l_nonneg BWb BB (-v ^ 2)] at h1
  have h2 : L * (Cp * ((1 + L * N) * m) * (C₂ * (z + v ^ 2) + v * (C₀ * δ)))
      ≤ η / 4 * (z + v ^ 2) := by
    have mv : m * v ≤ C₁ * (z + v ^ 2) := by
      have h3 := mul_le_mul_of_nonneg_right mC v0
      have h4 := mul_le_mul_of_nonneg_left v1 z0
      have h5 := mul_le_mul_of_nonneg_left
        (show z * v + v ^ 2 ≤ z + v ^ 2 by linarith only [h4]) C10
      linear_combination h3 + h5
    have h6 := mul_le_mul_of_nonneg_right a zv
    have h7 := mul_le_mul_of_nonneg_left mv
      (show 0 ≤ L * Cp * (1 + L * N) * C₀ * δ by positivity)
    have h8 := mul_le_mul_of_nonneg_right c zv
    linear_combination h6 + h7 + h8
  have h3 : |rowSum l BW - s * (1 - s)| ≤ η / 4 := by
    have a' := H.l_near BW _ BWb
    have e : |nu P s r p BW / nu P s r p W - s * (1 - s)| ≤ η / 8 := by
      have su0 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.2 hs.2)
      have su1 : s * (1 - s) ≤ 1 := by nlinarith only [hs.1, hs.2]
      have η20 : 0 ≤ η₂ := (abs_nonneg _).trans k1
      have k2 := abs_le.1 k1
      have k3' := abs_le.1 k3
      have k5 := mul_le_mul_of_nonneg_left k3'.1 su0
      have k6 := mul_le_mul_of_nonneg_left k3'.2 su0
      have k7 := mul_le_mul_of_nonneg_right su1 η20
      have k8 := mul_le_mul_of_nonneg_left b (show 0 ≤ η / 4 by positivity)
      rw [div_sub' b0.ne', abs_div, abs_of_pos b0, div_le_iff₀ b0, abs_le]
      constructor <;> nlinarith only [k2.1, k2.2, k4, k5, k6, k7, k8]
    have := abs_sub_le (rowSum l BW) (nu P s r p BW / nu P s r p W) (s * (1 - s))
    linarith only [this, a', c5, e]
  have h4 : |v ^ 2 * (rowSum l BW - s * (1 - s))| ≤ η / 4 * (z + v ^ 2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg v), mul_comm]
    exact mul_le_mul h3 (le_add_of_nonneg_left z0) (sq_nonneg v) (by positivity)
  have h5 := abs_le.1 (h1.trans h2)
  have h6 := abs_le.1 h4
  exact abs_le.2 ⟨by linarith only [h5.1, h6.1], by linarith only [h5.2, h6.2]⟩

end ProjectAsm
end StageB
end ArwLongrange
