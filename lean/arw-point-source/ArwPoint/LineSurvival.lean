/-
The survival factor of the killed walk on a segment: the walk on `{0, ..., s - 1}` is still alive
at time `t` with probability at most `2 exp (- t / (8 s ^ 2))`. The test function is a cosine
which is positive at the two points next to the segment.
-/
import ArwPoint.PiecesA
import ArwPoint.KilledImages

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical Nat

namespace ArwPoint

private lemma walk_entry_nonneg (s : ℕ) (x y : Fin s) : 0 ≤ lineWalk s x y := by
  unfold lineWalk
  rw [Matrix.of_apply]
  split_ifs <;> norm_num

private lemma walk_mulVec_mono (s : ℕ) {f g : Fin s → ℝ} (h : ∀ y, f y ≤ g y) (x : Fin s) :
    (lineWalk s).mulVec f x ≤ (lineWalk s).mulVec g x := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (walk_entry_nonneg s x y)

/-- A nonnegative function with `W f ≤ c f` is decreased by the factor `c` at every step. -/
private lemma walk_pow_le (s : ℕ) (f : Fin s → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ y, (lineWalk s).mulVec f y ≤ c * f y) (k : ℕ) (x : Fin s) :
    (lineWalk s ^ k).mulVec f x ≤ c ^ k * f x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    refine (walk_mulVec_mono s (g := c ^ k • f) ih x).trans ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h x) (pow_nonneg hc k)

open scoped Matrix.Norms.Operator in
private lemma exp_entry_series (s : ℕ) (t : ℝ) (x y : Fin s) :
    HasSum (fun k : ℕ => (k ! : ℝ)⁻¹ * (t ^ k * (lineWalk s ^ k) x y))
      (NormedSpace.exp (t • lineWalk s) x y) := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • lineWalk s)).mapL
    (Matrix.entryLinearMap ℝ ℝ x y).toContinuousLinearMap
  refine h.congr_fun fun k => ?_
  simp [smul_pow]

private lemma exp_walk_mulVec_le (s : ℕ) (t : ℝ) (ht : 0 ≤ t) (f : Fin s → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ y, (lineWalk s).mulVec f y ≤ c * f y) (x : Fin s) :
    ∑ y, NormedSpace.exp (t • lineWalk s) x y * f y ≤ Real.exp (t * c) * f x := by
  have h1 : HasSum (fun k : ℕ => ∑ y, (k ! : ℝ)⁻¹ * (t ^ k * (lineWalk s ^ k) x y) * f y)
      (∑ y, NormedSpace.exp (t • lineWalk s) x y * f y) :=
    hasSum_sum fun y _ => (exp_entry_series s t x y).mul_right _
  have h2 : HasSum (fun k : ℕ => (t * c) ^ k / k ! * f x) (Real.exp (t * c) * f x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (t * c)).mul_right _
  refine hasSum_le (fun k => ?_) h1 h2
  have e : ∑ y, (k ! : ℝ)⁻¹ * (t ^ k * (lineWalk s ^ k) x y) * f y
      = (k ! : ℝ)⁻¹ * t ^ k * (lineWalk s ^ k).mulVec f x := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e]
  calc (k ! : ℝ)⁻¹ * t ^ k * (lineWalk s ^ k).mulVec f x
      ≤ (k ! : ℝ)⁻¹ * t ^ k * (c ^ k * f x) :=
        mul_le_mul_of_nonneg_left (walk_pow_le s f c hc h k x) (by positivity)
    _ = (t * c) ^ k / k ! * f x := by rw [mul_pow]; ring

private lemma exp_shift (s : ℕ) (t : ℝ) (x y : Fin s) :
    NormedSpace.exp (t • (lineWalk s - 1)) x y
      = NormedSpace.exp (t • lineWalk s) x y * Real.exp (-t) := by
  have e : t • (lineWalk s - 1)
      = t • lineWalk s + Matrix.diagonal (fun _ : Fin s => -t) := by
    rw [smul_sub, sub_eq_add_neg, Matrix.smul_one_eq_diagonal, Matrix.diagonal_neg]
  have hc : Commute (t • lineWalk s) (Matrix.diagonal (fun _ : Fin s => -t)) := by
    rw [← Matrix.smul_one_eq_diagonal]
    exact (Commute.one_right _).smul_right _
  rw [e, Matrix.exp_add_of_commute _ _ hc, Matrix.exp_diagonal, Matrix.mul_diagonal,
    Pi.coe_exp, Real.exp_eq_exp_ℝ]

private lemma half_le_cos {a : ℝ} (ha : |a| ≤ Real.pi / 4) : 1 / 2 ≤ Real.cos a := by
  have hp := Real.pi_pos
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg a) (by linarith) (by linarith)

/-- The cosine on the segment, its two neighbours included. -/
private lemma cos_walk (s : ℕ) (θ : ℝ) (hθ : θ = Real.pi / (2 * ((s : ℝ) + 1))) (y : Fin s) :
    (lineWalk s).mulVec (fun z : Fin s => Real.cos (θ * ((z : ℝ) - ((s : ℝ) - 1) / 2))) y
      ≤ Real.cos θ * Real.cos (θ * ((y : ℝ) - ((s : ℝ) - 1) / 2)) := by
  have hp := Real.pi_pos
  set g : ℤ → ℝ := fun z => Real.cos (θ * ((z : ℝ) - ((s : ℝ) - 1) / 2)) with hg
  set f : ℤ → ℝ := fun z => if z = -1 ∨ z = (s : ℤ) then 0 else g z with hf
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθs : θ * (((s : ℝ) + 1) / 2) = Real.pi / 4 := by
    have : (s : ℝ) + 1 ≠ 0 := by positivity
    rw [hθ]; field_simp; ring
  have hg1 : 0 ≤ g (-1) := by
    have : θ * ((((-1 : ℤ)) : ℝ) - ((s : ℝ) - 1) / 2) = -(Real.pi / 4) := by
      rw [← hθs]; push_cast; ring
    simp only [hg, this, Real.cos_neg, Real.cos_pi_div_four]
    positivity
  have hg2 : 0 ≤ g s := by
    have : θ * ((((s : ℤ)) : ℝ) - ((s : ℝ) - 1) / 2) = Real.pi / 4 := by
      rw [← hθs]; push_cast; ring
    simp only [hg, this, Real.cos_pi_div_four]
    positivity
  have hy := y.isLt
  have hfy : ∀ z : Fin s, f z = g z := fun z => by
    have := z.isLt
    simp only [hf]
    rw [ite_eq_right (by omega)]
  have hfg : ∀ z : ℤ, -1 ≤ z → z ≤ s → f z ≤ g z := fun z _ _ => by
    simp only [hf]
    split_ifs with h
    · rcases h with h | h <;> subst h <;> assumption
    · exact le_rfl
  have hW := lineWalk_mulVec s f (by simp [hf]) (by simp [hf]) y
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hW
  have e : (fun z : Fin s => Real.cos (θ * ((z : ℝ) - ((s : ℝ) - 1) / 2)))
      = fun z : Fin s => f z := by
    funext z
    rw [hfy z]
    simp [hg]
  have e' : Real.cos (θ * ((y : ℝ) - ((s : ℝ) - 1) / 2)) = f y := by
    rw [hfy y]
    simp [hg]
  have hsum : g ((y : ℤ) - 1) + g ((y : ℤ) + 1) = 2 * Real.cos θ * g y := by
    simp only [hg]
    push_cast
    rw [show θ * ((y : ℝ) - 1 - ((s : ℝ) - 1) / 2)
          = θ * ((y : ℝ) - ((s : ℝ) - 1) / 2) - θ by ring,
      show θ * ((y : ℝ) + 1 - ((s : ℝ) - 1) / 2)
          = θ * ((y : ℝ) - ((s : ℝ) - 1) / 2) + θ by ring, Real.cos_sub, Real.cos_add]
    ring
  rw [e, e', hfy y]
  have h1 := hfg ((y : ℤ) - 1) (by omega) (by omega)
  have h2 := hfg ((y : ℤ) + 1) (by omega) (by omega)
  rw [hfy y] at hW
  linarith

private lemma sum_killedLine (s : ℕ) (t : ℝ) (x : Fin s) :
    ∑ y ∈ Finset.Ico (0 : ℤ) s, killedLine s t x y
      = ∑ y : Fin s, NormedSpace.exp (t • (lineWalk s - 1)) x y := by
  refine (Finset.sum_bij (fun (y : Fin s) _ => (y : ℤ)) (fun y _ => ?_) (fun a _ b _ h => ?_)
    (fun z hz => ?_) fun y _ => ?_).symm
  · have := y.isLt
    exact Finset.mem_Ico.2 (by omega)
  · exact Fin.ext (by exact_mod_cast h)
  · rw [Finset.mem_Ico] at hz
    exact ⟨⟨z.toNat, by omega⟩, Finset.mem_univ _, by simp [hz.1]⟩
  · have := y.isLt
    unfold killedLine
    rw [dite_eq_left (show (0 : ℤ) ≤ (y : ℤ) ∧ (y : ℤ).toNat < s by omega)]
    congr 1

theorem LineSurvival_holds : LineSurvival := by
  refine ⟨1 / 8, by norm_num, 2, fun s t hs ht x => ?_⟩
  have hp := Real.pi_pos
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  set θ : ℝ := Real.pi / (2 * ((s : ℝ) + 1)) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ4 : θ ≤ Real.pi / 4 := by
    rw [hθ]
    exact div_le_div_of_nonneg_left hp.le (by norm_num) (by linarith)
  have hc : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  set g : Fin s → ℝ := fun z => Real.cos (θ * ((z : ℝ) - ((s : ℝ) - 1) / 2)) with hg
  have hlow : ∀ z : Fin s, 1 / 2 ≤ g z := fun z => by
    refine half_le_cos ?_
    have hz : (z : ℝ) + 1 ≤ s := by exact_mod_cast z.isLt
    have hz0 : (0 : ℝ) ≤ (z : ℕ) := Nat.cast_nonneg _
    have h1 : |(z : ℝ) - ((s : ℝ) - 1) / 2| ≤ ((s : ℝ) + 1) / 2 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : θ * (((s : ℝ) + 1) / 2) = Real.pi / 4 := by
      have : (s : ℝ) + 1 ≠ 0 := by positivity
      rw [hθ]; field_simp; ring
    rw [abs_mul, abs_of_nonneg hθ0, ← h2]
    exact mul_le_mul_of_nonneg_left h1 hθ0
  have hser := exp_walk_mulVec_le s t ht g (Real.cos θ) hc (cos_walk s θ hθ) x
  have hrow : ∑ y : Fin s, NormedSpace.exp (t • lineWalk s) x y * (1 / 2)
      ≤ ∑ y, NormedSpace.exp (t • lineWalk s) x y * g y := by
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hlow y) ?_
    refine (exp_entry_series s t x y).nonneg fun k => ?_
    have : 0 ≤ (lineWalk s ^ k) x y :=
      Matrix.pow_apply_nonneg (walk_entry_nonneg s) k x y
    positivity
  have hrow2 : ∑ y : Fin s, NormedSpace.exp (t • lineWalk s) x y
      ≤ 2 * Real.exp (t * Real.cos θ) := by
    rw [← Finset.sum_mul] at hrow
    have h1 : Real.exp (t * Real.cos θ) * g x ≤ Real.exp (t * Real.cos θ) :=
      mul_le_of_le_one_right (Real.exp_nonneg _) (Real.cos_le_one _)
    linarith
  have hgap : 1 / 8 / (s : ℝ) ^ 2 ≤ 1 - Real.cos θ := by
    have h1 := Real.cos_le_one_sub_mul_cos_sq (x := θ)
      (by rw [abs_of_nonneg hθ0]; linarith)
    have h2 : 2 / Real.pi ^ 2 * θ ^ 2 = 1 / (2 * ((s : ℝ) + 1) ^ 2) := by
      have : (s : ℝ) + 1 ≠ 0 := by positivity
      rw [hθ]; field_simp
    have h3 : 1 / 8 / (s : ℝ) ^ 2 ≤ 1 / (2 * ((s : ℝ) + 1) ^ 2) := by
      rw [div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
    linarith
  rw [sum_killedLine, Finset.sum_congr rfl fun y _ => exp_shift s t x y, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right hrow2 (Real.exp_nonneg _)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  have := mul_le_mul_of_nonneg_left hgap ht
  have e : -(1 / 8) * t / (s : ℝ) ^ 2 = -(t * (1 / 8 / (s : ℝ) ^ 2)) := by ring
  rw [e]
  linarith

end ArwPoint
