import FourSectors.Statements

/-!
The violations cross the rectangle: the lemmas inside `Crossing`, as statements, and the derivation of `Crossing`
from them. A cone about the limit direction replaces the arc of directions.
-/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

/-- `y` lies in the closed cone of half-angle `δ` about the unit vector `ξ`. -/
def InCone (ξ : ℂ) (δ : ℝ) (y : Z2) : Prop := Real.cos δ * zdNorm y ≤ Inner.inner ℝ ξ (toC y)

/-- A path in `D_v` from `x` that stays in the cone and near the circle, and leaves the cone with its last step. -/
structure ExitPath (G : Agg) (v : Z2) (ξ : ℂ) (δ : ℝ) (x : Z2) (m : ℕ) (q : ℕ → Z2) : Prop where
  start : q 0 = x
  next : ∀ k < m, ∃ d, q (k + 1) = q k + step d
  mem : ∀ k ≤ m, q k ∈ Dset G v
  cone : ∀ k < m, InCone ξ δ (q k)
  near : ∀ k < m, |G.r - zdNorm (q k)| ≤ (ell G.r : ℝ)
  exit_far : G.r / 2 ≤ zdNorm (q m)
  exit_pos : 0 ≤ Inner.inner ℝ ξ (toC (q m))
  exit_out : ¬ InCone ξ δ (q m)

/-- A site of `D_v` whose direction has a positive product with `v` is near the circle. -/
def ArcDepth : Prop := ∀ (v : Z2) (c : ℝ), 0 < c → ∃ r₀ : ℝ, ∀ G : Agg, r₀ ≤ G.r → ∀ y ∈ Dset G v,
  G.r / 2 ≤ zdNorm y → c * zdNorm y ≤ Inner.inner ℝ (toC y) (toC v) → |G.r - zdNorm y| ≤ (ell G.r : ℝ)

/-- From a site of `D_v` in the cone, the path to the origin leaves the cone while it is still near the circle. -/
def ExitPaths : Prop := ∀ (v : Z2) (ξ : ℂ) (δ c : ℝ), ‖ξ‖ = 1 → 0 < δ → δ ≤ Real.pi / 6 → 0 < c →
  (∀ y : Z2, InCone ξ δ y → c * zdNorm y ≤ Inner.inner ℝ (toC y) (toC v)) →
  ∃ r₀ : ℝ, ∀ G : Agg, r₀ ≤ G.r → ∀ x ∈ Dset G v, G.r / 2 ≤ zdNorm x → InCone ξ δ x →
    ∃ (m : ℕ) (q : ℕ → Z2), ExitPath G v ξ δ x m q

/-- Compactness of the circle: the directions of violations have a limit direction. -/
def LimitDirection : Prop := ∀ (v : Z2) (η : ℝ), 0 < η → ¬ Direction v η → ∃ ξ : ℂ, ‖ξ‖ = 1 ∧
  η ≤ Inner.inner ℝ ξ (toC v) ∧ ∀ ε : ℝ, 0 < ε → ∀ r₀ : ℝ, ∃ G : Agg, r₀ ≤ G.r ∧ ∃ x ∈ Dset G v,
    G.r / 2 ≤ zdNorm x ∧ ‖toC x - (zdNorm x : ℂ) * ξ‖ ≤ ε * zdNorm x

/-- A path as above whose ends lie on different sides of the ray through `ν` meets every level near that ray. -/
def CrossFromPath : Prop := ∀ a : ℝ, 0 < a → ∃ r₀ : ℝ, ∀ (G : Agg) (v x : Z2) (ξ ν : ℂ) (δ s : ℝ) (m : ℕ) (q : ℕ → Z2),
  r₀ ≤ G.r → ExitPath G v ξ δ x m q → G.r / 2 ≤ zdNorm x → ‖ν‖ = 1 → (s = 1 ∨ s = -1) →
  (∀ y : Z2, InCone ξ δ y → zdNorm y / 2 ≤ Inner.inner ℝ ν (toC y)) →
  s * Inner.inner ℝ (Complex.I * ν) (toC x) ≤ -(a * zdNorm x) →
  a * zdNorm (q m) ≤ s * Inner.inner ℝ (Complex.I * ν) (toC (q m)) → CrossingData G v ν

/-! ### Coordinates along and across a direction -/

/-- The coordinate of `y` along the direction of angle `α`. -/
noncomputable def alongAngle (α : ℝ) (y : Z2) : ℝ := Real.cos α * y 0 + Real.sin α * y 1

/-- The coordinate of `y` across the direction of angle `α`. -/
noncomputable def acrossAngle (α : ℝ) (y : Z2) : ℝ := -Real.sin α * y 0 + Real.cos α * y 1

theorem inner_along (α : ℝ) (y : Z2) : Inner.inner ℝ (Complex.exp (α * Complex.I)) (toC y) = alongAngle α y := by
  simp [Complex.inner, toC, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, alongAngle]
  ring

theorem inner_across (α : ℝ) (y : Z2) :
    Inner.inner ℝ (Complex.I * Complex.exp (α * Complex.I)) (toC y) = acrossAngle α y := by
  simp [Complex.inner, toC, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, acrossAngle]
  ring

theorem along_sq_add (α : ℝ) (y : Z2) : alongAngle α y ^ 2 + acrossAngle α y ^ 2 = zdNorm y ^ 2 := by
  rw [show zdNorm y ^ 2 = (y 0 : ℝ) ^ 2 + (y 1 : ℝ) ^ 2 by simpa using PotentialKernel.zdNorm_sq y, alongAngle, acrossAngle]
  linear_combination ((y 0 : ℝ) ^ 2 + (y 1 : ℝ) ^ 2) * Real.sin_sq_add_cos_sq α

theorem along_add (α β : ℝ) (y : Z2) : alongAngle (α + β) y = Real.cos β * alongAngle α y + Real.sin β * acrossAngle α y := by
  rw [alongAngle, alongAngle, acrossAngle, Real.cos_add, Real.sin_add]; ring

theorem across_add (α β : ℝ) (y : Z2) : acrossAngle (α + β) y = Real.cos β * acrossAngle α y - Real.sin β * alongAngle α y := by
  rw [acrossAngle, alongAngle, acrossAngle, Real.cos_add, Real.sin_add]; ring

theorem inner_toC (α : ℝ) (y v : Z2) :
    Inner.inner ℝ (toC y) (toC v) = alongAngle α y * alongAngle α v + acrossAngle α y * acrossAngle α v := by
  have h : Inner.inner ℝ (toC y) (toC v) = (y 0 : ℝ) * v 0 + y 1 * v 1 := by
    simp [Complex.inner, toC]; ring
  rw [h, alongAngle, alongAngle, acrossAngle, acrossAngle]
  linear_combination -((y 0 : ℝ) * v 0 + y 1 * v 1) * Real.sin_sq_add_cos_sq α

theorem sq_norm_sub (α c : ℝ) (y : Z2) :
    ‖toC y - (c : ℂ) * Complex.exp (α * Complex.I)‖ ^ 2 = (alongAngle α y - c) ^ 2 + acrossAngle α y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [toC, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, alongAngle, acrossAngle]
  linear_combination (c ^ 2 - (y 0 : ℝ) ^ 2 - (y 1 : ℝ) ^ 2) * Real.sin_sq_add_cos_sq α

theorem abs_across_le (α : ℝ) (y : Z2) : |acrossAngle α y| ≤ zdNorm y :=
  abs_le_of_sq_le_sq (by nlinarith [along_sq_add α y, sq_nonneg (alongAngle α y)]) (BallExit.zdNorm_nonneg y)

theorem inCone_iff (α δ : ℝ) (y : Z2) :
    InCone (Complex.exp (α * Complex.I)) δ y ↔ Real.cos δ * zdNorm y ≤ alongAngle α y := by
  rw [InCone, inner_along]

theorem across_le_of_cone {α δ : ℝ} {y : Z2} (hc : 0 ≤ Real.cos δ) (hs : 0 ≤ Real.sin δ)
    (h : Real.cos δ * zdNorm y ≤ alongAngle α y) : |acrossAngle α y| ≤ Real.sin δ * zdNorm y := by
  have h0 := BallExit.zdNorm_nonneg y
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have h1 : (Real.cos δ * zdNorm y) ^ 2 ≤ alongAngle α y ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  linear_combination h1 + along_sq_add α y - zdNorm y ^ 2 * Real.sin_sq_add_cos_sq δ

theorem le_across_of_not_cone {α δ : ℝ} {y : Z2} (hs : 0 ≤ Real.sin δ) (h0 : 0 ≤ alongAngle α y)
    (h : alongAngle α y ≤ Real.cos δ * zdNorm y) : Real.sin δ * zdNorm y ≤ |acrossAngle α y| := by
  have := BallExit.zdNorm_nonneg y
  rw [← abs_of_nonneg (show 0 ≤ Real.sin δ * zdNorm y by positivity)]
  apply sq_le_sq.1
  have h1 : alongAngle α y ^ 2 ≤ (Real.cos δ * zdNorm y) ^ 2 := pow_le_pow_left₀ h0 h 2
  linear_combination h1 - along_sq_add α y + zdNorm y ^ 2 * Real.sin_sq_add_cos_sq δ

/-! ### The derivation -/

/-- One of two alternatives that get harder with `r` holds for every `r`. -/
theorem side_of {P Q : ℝ → Prop} (hP : ∀ a b, a ≤ b → P b → P a) (hQ : ∀ a b, a ≤ b → Q b → Q a)
    (h : ∀ r, P r ∨ Q r) : (∀ r, P r) ∨ ∀ r, Q r := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hc
  rcases h (max a b) with h | h
  · exact ha (hP _ _ (le_max_left _ _) h)
  · exact hb (hQ _ _ (le_max_right _ _) h)

/-- Violations near the direction `α` whose path leaves the cone on the side `s`. -/
def SideExit (v : Z2) (α δ ε s r₀ : ℝ) : Prop := ∃ G : Agg, r₀ ≤ G.r ∧ ∃ (x : Z2) (m : ℕ) (q : ℕ → Z2),
  ExitPath G v (Complex.exp (α * Complex.I)) δ x m q ∧ G.r / 2 ≤ zdNorm x ∧
  |alongAngle α x - zdNorm x| ≤ ε * zdNorm x ∧ |acrossAngle α x| ≤ ε * zdNorm x ∧
  Real.sin δ * zdNorm (q m) ≤ s * acrossAngle α (q m)

theorem exists_side {v : Z2} {α δ ε r₁ : ℝ} (hs : 0 ≤ Real.sin δ) (hε : 0 < ε) (hεc : ε ≤ 1 - Real.cos δ)
    (hlim : ∀ r₀ : ℝ, ∃ G : Agg, r₀ ≤ G.r ∧ ∃ x ∈ Dset G v,
      G.r / 2 ≤ zdNorm x ∧ ‖toC x - (zdNorm x : ℂ) * Complex.exp (α * Complex.I)‖ ≤ ε * zdNorm x)
    (hpath : ∀ G : Agg, r₁ ≤ G.r → ∀ x ∈ Dset G v, G.r / 2 ≤ zdNorm x → InCone (Complex.exp (α * Complex.I)) δ x →
      ∃ (m : ℕ) (q : ℕ → Z2), ExitPath G v (Complex.exp (α * Complex.I)) δ x m q) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ r₀, SideExit v α δ ε s r₀ := by
  have hmono : ∀ s a b, a ≤ b → SideExit v α δ ε s b → SideExit v α δ ε s a :=
    fun s a b hab ⟨G, hG, h⟩ => ⟨G, hab.trans hG, h⟩
  have hboth : ∀ r₀, SideExit v α δ ε 1 r₀ ∨ SideExit v α δ ε (-1) r₀ := by
    intro r₀
    obtain ⟨G, hG, x, hxD, hxr, hxε⟩ := hlim (max r₀ r₁)
    have h0 := BallExit.zdNorm_nonneg x
    have hdiff : (alongAngle α x - zdNorm x) ^ 2 + acrossAngle α x ^ 2 ≤ (ε * zdNorm x) ^ 2 := by
      rw [← sq_norm_sub]; exact pow_le_pow_left₀ (norm_nonneg _) hxε 2
    have hX : |alongAngle α x - zdNorm x| ≤ ε * zdNorm x :=
      abs_le_of_sq_le_sq (by linarith [sq_nonneg (acrossAngle α x)]) (by positivity)
    have hY : |acrossAngle α x| ≤ ε * zdNorm x :=
      abs_le_of_sq_le_sq (by linarith [sq_nonneg (alongAngle α x - zdNorm x)]) (by positivity)
    have hin : Real.cos δ * zdNorm x ≤ alongAngle α x := by
      have h1 := (abs_le.1 hX).1
      have h2 : ε * zdNorm x ≤ (1 - Real.cos δ) * zdNorm x := by gcongr
      linarith
    obtain ⟨m, q, hq⟩ := hpath G ((le_max_right _ _).trans hG) x hxD hxr ((inCone_iff _ _ _).2 hin)
    have hout := hq.exit_out
    rw [inCone_iff, not_le] at hout
    have hpos := hq.exit_pos
    rw [inner_along] at hpos
    have hYq := le_across_of_not_cone hs hpos hout.le
    rcases le_total 0 (acrossAngle α (q m)) with h | h
    · rw [abs_of_nonneg h] at hYq
      exact Or.inl ⟨G, (le_max_left _ _).trans hG, x, m, q, hq, hxr, hX, hY, by rwa [one_mul]⟩
    · rw [abs_of_nonpos h] at hYq
      exact Or.inr ⟨G, (le_max_left _ _).trans hG, x, m, q, hq, hxr, hX, hY, by rwa [neg_one_mul]⟩
  rcases side_of (hmono 1) (hmono (-1)) hboth with h | h
  exacts [⟨1, Or.inl rfl, h⟩, ⟨-1, Or.inr rfl, h⟩]

/-- A badly approximable direction at an angle between `δ/3` and `2δ/3` on the side `s`. -/
theorem exists_direction (hI : Irrational2) (α : ℝ) {δ s : ℝ} (hδ : 0 < δ) (hs : s = 1 ∨ s = -1) :
    ∃ b : ℝ, δ / 3 < b ∧ b < 2 * δ / 3 ∧ ∃ B : ℝ, 0 < B ∧
      BadlyApprox (Complex.exp (((α + s * b : ℝ) : ℂ) * Complex.I)) B := by
  rcases hs with rfl | rfl
  · obtain ⟨θ, hθ, B, hB, h⟩ := hI (α + δ / 3) (α + 2 * δ / 3) (by linarith)
    refine ⟨θ - α, by linarith [hθ.1], by linarith [hθ.2], B, hB, ?_⟩
    rwa [show α + 1 * (θ - α) = θ by ring]
  · obtain ⟨θ, hθ, B, hB, h⟩ := hI (α - 2 * δ / 3) (α - δ / 3) (by linarith)
    refine ⟨α - θ, by linarith [hθ.2], by linarith [hθ.1], B, hB, ?_⟩
    rwa [show α + -1 * (α - θ) = θ by ring]

theorem along_turn (α b : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) (y : Z2) :
    alongAngle (α + s * b) y = Real.cos b * alongAngle α y + Real.sin b * (s * acrossAngle α y) := by
  rw [along_add]; rcases hs with rfl | rfl <;> simp

theorem across_turn (α b : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) (y : Z2) :
    s * acrossAngle (α + s * b) y = Real.cos b * (s * acrossAngle α y) - Real.sin b * alongAngle α y := by
  rw [across_add]
  rcases hs with rfl | rfl
  · simp
  · simp; ring

theorem abs_side {s : ℝ} (hs : s = 1 ∨ s = -1) (t : ℝ) : |s * t| = |t| := by
  rcases hs with rfl | rfl <;> simp

/-- In the turned coordinates the start lies on one side and the exit on the other; the cone lies about the ray. -/
theorem turned {α δ b s : ℝ} (hs : s = 1 ∨ s = -1) (hδ : 0 < δ) (hδ6 : δ ≤ Real.pi / 6) (h1 : δ / 3 < b)
    (h2 : b < 2 * δ / 3) :
    (∀ y : Z2, Real.cos δ * zdNorm y ≤ alongAngle α y → zdNorm y / 2 ≤ alongAngle (α + s * b) y) ∧
    (∀ x : Z2, |alongAngle α x - zdNorm x| ≤ Real.sin (δ / 3) / 4 * zdNorm x →
      |acrossAngle α x| ≤ Real.sin (δ / 3) / 4 * zdNorm x →
      s * acrossAngle (α + s * b) x ≤ -(Real.sin (δ / 3) / 2 * zdNorm x)) ∧
    (∀ y : Z2, alongAngle α y ≤ Real.cos δ * zdNorm y → Real.sin δ * zdNorm y ≤ s * acrossAngle α y →
      Real.sin (δ / 3) / 2 * zdNorm y ≤ s * acrossAngle (α + s * b) y) := by
  have hπ := Real.pi_pos
  have hS0 : 0 < Real.sin (δ / 3) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hS1 := Real.sin_le_one (δ / 3)
  have hSb : Real.sin (δ / 3) ≤ Real.sin b := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h1.le
  have hsδ : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ.le (by linarith)
  have hcδ : 0 ≤ Real.cos δ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcb : 0 ≤ Real.cos b := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcb1 := Real.cos_le_one b
  have hsb : 0 ≤ Real.sin b := hS0.le.trans hSb
  refine ⟨fun y hy => ?_, fun x hX hY => ?_, fun y hX hY => ?_⟩
  · have h0 := BallExit.zdNorm_nonneg y
    rw [along_turn α b hs]
    have h3 := (abs_le.1 ((abs_side hs _).le.trans (across_le_of_cone hcδ hsδ hy))).1
    have h4 := mul_le_mul_of_nonneg_left h3 hsb
    have h5 := mul_le_mul_of_nonneg_left hy hcb
    have h6 : (1 : ℝ) / 2 ≤ Real.cos (b + δ) := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rw [Real.cos_add] at h6
    have h7 := mul_le_mul_of_nonneg_right h6 h0
    linarith
  · have h0 := BallExit.zdNorm_nonneg x
    rw [across_turn α b hs]
    have h3 := (abs_le.1 ((abs_side hs _).le.trans hY)).2
    have h4 := (abs_le.1 hX).1
    have h5 : Real.sin (δ / 3) / 4 * zdNorm x ≤ 1 / 4 * zdNorm x := by gcongr
    have h6 : Real.cos b * (s * acrossAngle α x) ≤ Real.sin (δ / 3) / 4 * zdNorm x := by
      refine (mul_le_mul_of_nonneg_left h3 hcb).trans ?_
      exact mul_le_of_le_one_left (by positivity) hcb1
    have h7 : Real.sin (δ / 3) * (3 / 4 * zdNorm x) ≤ Real.sin b * alongAngle α x :=
      mul_le_mul hSb (by linarith) (by positivity) hsb
    linarith
  · have h0 := BallExit.zdNorm_nonneg y
    rw [across_turn α b hs]
    have h3 := mul_le_mul_of_nonneg_left hY hcb
    have h4 := mul_le_mul_of_nonneg_left hX hsb
    have h5 : Real.sin (δ / 3) ≤ Real.sin (δ - b) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Real.sin_sub] at h5
    have h6 := mul_le_mul_of_nonneg_right h5 h0
    have h7 : 0 ≤ Real.sin (δ / 3) * zdNorm y := by positivity
    linarith

/-- The product with `v` stays positive in the cone and in the turned direction. -/
theorem product_pos {α δ η b s : ℝ} {v : Z2} (hs : s = 1 ∨ s = -1) (hδ : 0 < δ) (hδ6 : δ ≤ Real.pi / 6)
    (hη : 0 < η) (hδv : δ * zdNorm v ≤ η / 4) (hv : η ≤ alongAngle α v) (h1 : 0 < b) (h2 : b < δ) :
    (∀ y : Z2, Real.cos δ * zdNorm y ≤ alongAngle α y → η / 2 * zdNorm y ≤ Inner.inner ℝ (toC y) (toC v)) ∧
      η / 2 ≤ alongAngle (α + s * b) v := by
  have hπ := Real.pi_pos
  have hc6 : (3 : ℝ) / 4 ≤ Real.cos (Real.pi / 6) := by
    rw [Real.cos_pi_div_six]
    have : (3 : ℝ) / 2 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have hcδ : (3 : ℝ) / 4 ≤ Real.cos δ := hc6.trans (Real.cos_le_cos_of_nonneg_of_le_pi hδ.le (by linarith) hδ6)
  have hcb : (3 : ℝ) / 4 ≤ Real.cos b := hcδ.trans (Real.cos_le_cos_of_nonneg_of_le_pi h1.le (by linarith) h2.le)
  have hsδ : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ.le (by linarith)
  have hsb : 0 ≤ Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi h1.le (by linarith)
  have hv0 := BallExit.zdNorm_nonneg v
  constructor
  · intro y hy
    have h0 := BallExit.zdNorm_nonneg y
    rw [inner_toC α]
    have h3 : 3 / 4 * zdNorm y * η ≤ alongAngle α y * alongAngle α v :=
      mul_le_mul ((mul_le_mul_of_nonneg_right hcδ h0).trans hy) hv hη.le (le_trans (by positivity) hy)
    have h4 : |acrossAngle α y * acrossAngle α v| ≤ η / 4 * zdNorm y := by
      rw [abs_mul]
      calc |acrossAngle α y| * |acrossAngle α v| ≤ Real.sin δ * zdNorm y * zdNorm v :=
            mul_le_mul (across_le_of_cone (by linarith) hsδ hy) (abs_across_le α v) (abs_nonneg _) (by positivity)
        _ ≤ δ * zdNorm y * zdNorm v := by gcongr; exact Real.sin_le hδ.le
        _ = δ * zdNorm v * zdNorm y := by ring
        _ ≤ η / 4 * zdNorm y := by gcongr
    have h5 := (abs_le.1 h4).1
    linarith
  · rw [along_turn α b hs]
    have h3 : 3 / 4 * η ≤ Real.cos b * alongAngle α v := mul_le_mul hcb hv hη.le (by linarith)
    have h4 : |Real.sin b * (s * acrossAngle α v)| ≤ η / 4 := by
      rw [abs_mul, abs_side hs, abs_of_nonneg hsb]
      calc Real.sin b * |acrossAngle α v| ≤ δ * zdNorm v :=
            mul_le_mul ((Real.sin_le h1.le).trans h2.le) (abs_across_le α v) (abs_nonneg _) hδ.le
        _ ≤ η / 4 := hδv
    have h5 := (abs_le.1 h4).1
    linarith

theorem crossing_of_parts (hL : LimitDirection) (hE : ExitPaths) (hI : Irrational2) (hX : CrossFromPath) :
    Crossing := by
  intro v hv η hη hnot
  obtain ⟨ξ, hξ, hξv, hlim⟩ := hL v η hη hnot
  have hv1 : 1 ≤ zdNorm v := BallGreens.one_le_zdNorm hv
  obtain ⟨α, rfl⟩ : ∃ α : ℝ, ξ = Complex.exp (α * Complex.I) :=
    ⟨Complex.arg ξ, by have := Complex.norm_mul_exp_arg_mul_I ξ; rw [hξ] at this; simpa using this.symm⟩
  rw [inner_along] at hξv
  obtain ⟨δ, hδ, hδ6, hδv⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ Real.pi / 6 ∧ δ * zdNorm v ≤ η / 4 := by
    refine ⟨min (Real.pi / 6) (η / (4 * zdNorm v)), lt_min (by positivity) (by positivity), min_le_left _ _, ?_⟩
    calc min (Real.pi / 6) (η / (4 * zdNorm v)) * zdNorm v ≤ η / (4 * zdNorm v) * zdNorm v := by
          gcongr; exact min_le_right _ _
      _ = η / 4 := by field_simp
  have hπ := Real.pi_pos
  have hS0 : 0 < Real.sin (δ / 3) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hsδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  have hcδ : Real.cos δ < 1 := by nlinarith [Real.sin_sq_add_cos_sq δ, Real.cos_le_one δ, sq_pos_of_pos hsδ]
  have hprod := (product_pos (b := δ / 2) (Or.inl rfl) hδ hδ6 hη hδv hξv (by linarith) (by linarith)).1
  obtain ⟨r₁, hr₁⟩ := hE v _ δ (η / 2) hξ hδ hδ6 (by positivity) fun y hy => hprod y ((inCone_iff _ _ _).1 hy)
  have hε : 0 < min (Real.sin (δ / 3) / 4) (1 - Real.cos δ) := lt_min (by positivity) (by linarith)
  obtain ⟨s, hs, hside⟩ := exists_side hsδ.le hε (min_le_right _ _) (hlim _ hε) hr₁
  obtain ⟨b, hb1, hb2, B, hB, hbad⟩ := exists_direction hI α hδ hs
  obtain ⟨hcone, hstart, hexit⟩ := turned (α := α) hs hδ hδ6 hb1 hb2
  refine ⟨_, B, Complex.norm_exp_ofReal_mul_I (α + s * b), hB, hbad, ?_, fun r₀ => ?_⟩
  · rw [inner_along]
    exact (product_pos hs hδ hδ6 hη hδv hξv (by linarith) (by linarith)).2
  · obtain ⟨r₂, hr₂⟩ := hX (Real.sin (δ / 3) / 2) (by positivity)
    obtain ⟨G, hG, x, m, q, hq, hxr, hXx, hYx, hYq⟩ := hside (max r₀ r₂)
    have h0 := BallExit.zdNorm_nonneg x
    have hout := hq.exit_out
    rw [inCone_iff, not_le] at hout
    have hle : min (Real.sin (δ / 3) / 4) (1 - Real.cos δ) * zdNorm x ≤ Real.sin (δ / 3) / 4 * zdNorm x := by
      gcongr; exact min_le_left _ _
    refine ⟨G, (le_max_left _ _).trans hG, hr₂ G v x _ _ δ s m q ((le_max_right _ _).trans hG) hq hxr
      (Complex.norm_exp_ofReal_mul_I _) hs (fun y hy => ?_) ?_ ?_⟩
    · rw [inner_along]; exact hcone y ((inCone_iff _ _ _).1 hy)
    · rw [inner_across]; exact hstart x (hXx.trans hle) (hYx.trans hle)
    · rw [inner_across]; exact hexit (q m) hout.le hYq

end AlignedRotor.FourSectors
