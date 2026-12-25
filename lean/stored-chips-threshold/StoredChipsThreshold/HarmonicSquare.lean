import StoredChipsThreshold.BumpLowerTest

/-!
The harmonic extension of the square of a linear function. Let `v` be the scalar product of `y - x`
with a unit vector. The mean of `v` over the neighbours of a site is `v`, and the mean of `v ^ 2` is
`v ^ 2 + 1 / d`; so on `Q` the extension of `v ^ 2` is `v ^ 2 + τ_Q / d`. At the centre `v = 0`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule Heights Concentration centred poissonInput)

namespace HeightStacks.Threshold

namespace HarmSq

variable {d : ℕ}

/-- The scalar product of `y - x` with `e`. -/
noncomputable def lin (e : Fin d → ℝ) (x y : Site d) : ℝ := ∑ i, e i * ((y i : ℝ) - x i)

lemma lin_self (e : Fin d → ℝ) (x : Site d) : lin e x x = 0 := by simp [lin]

lemma lin_nbr (e : Fin d → ℝ) (x y : Site d) (k : Fin d) (b : Bool) :
    lin e x (nbr y (k, b)) = lin e x y + (if b then (1 : ℝ) else -1) * e k := by
  have h : ∀ i, e i * ((nbr y (k, b) i : ℝ) - x i)
      = e i * ((y i : ℝ) - x i) + if i = k then (if b then (1 : ℝ) else -1) * e k else 0 := by
    intro i
    unfold nbr
    rw [Function.update_apply]
    by_cases hi : i = k
    · subst hi
      cases b <;> simp <;> ring
    · simp [hi]
  unfold lin
  simp only [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k]
  simp

lemma nbrAvg_add_mul (f g : Site d → ℝ) (c : ℝ) (y : Site d) :
    nbrAvg (fun w => f w + c * g w) y = nbrAvg f y + c * nbrAvg g y := by
  unfold nbrAvg
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma two_mul_ne [NeZero d] : (2 : ℝ) * (d : ℝ) ≠ 0 :=
  mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne d))

lemma nbrAvg_const [NeZero d] (c : ℝ) (y : Site d) : nbrAvg (fun _ => c) y = c := by
  unfold nbrAvg
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul, div_eq_iff two_mul_ne]
  push_cast
  ring

lemma nbrAvg_lin [NeZero d] (e : Fin d → ℝ) (x y : Site d) : nbrAvg (lin e x) y = lin e x y := by
  have hpair : ∀ k : Fin d, ∑ b : Bool, lin e x (nbr y (k, b)) = 2 * lin e x y := by
    intro k
    rw [Fintype.sum_bool]
    simp only [lin_nbr, ite_true, Bool.false_eq_true, ite_false]
    ring
  unfold nbrAvg
  rw [Fintype.sum_prod_type]
  simp only [hpair]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_iff two_mul_ne]
  ring

lemma nbrAvg_sq [NeZero d] {e : Fin d → ℝ} (he : ∑ i, e i ^ 2 = 1) (x y : Site d) :
    nbrAvg (fun w => lin e x w ^ 2) y = lin e x y ^ 2 + 1 / (d : ℝ) := by
  have hpair : ∀ k : Fin d, ∑ b : Bool, lin e x (nbr y (k, b)) ^ 2
      = 2 * lin e x y ^ 2 + 2 * e k ^ 2 := by
    intro k
    rw [Fintype.sum_bool]
    simp only [lin_nbr, ite_true, Bool.false_eq_true, ite_false]
    ring
  have h1 : (d : ℝ) * (1 / (d : ℝ)) = 1 := mul_one_div_cancel (Nat.cast_ne_zero.2 (NeZero.ne d))
  unfold nbrAvg
  rw [Fintype.sum_prod_type]
  simp only [hpair]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, he, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_iff two_mul_ne]
  linear_combination (-2) * h1

end HarmSq

theorem harm_sq_linear : HarmonicExtension → ∀ (d : ℕ) [NeZero d] (x : Site d) (L : ℕ), 1 ≤ L →
    ∀ e : Fin d → ℝ, ∑ i, e i ^ 2 = 1 →
      harm (centred x L) (fun y => (∑ i, e i * ((y i : ℝ) - x i)) ^ 2) x
        = gpot (centred x L) 1 x / d := by
  intro h3a d _ x L _ e he
  have hext : IsHarmExt (centred x L) (fun y => HarmSq.lin e x y ^ 2)
      fun y => HarmSq.lin e x y ^ 2 + 1 / (d : ℝ) * gpot (centred x L) 1 y := by
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · have h0 : gpot (centred x L) 1 y = 0 := dite_eq_right hy
      simp only [h0, mul_zero, add_zero]
    · have h1 : gpot (centred x L) 1 y - nbrAvg (gpot (centred x L) 1) y = 1 :=
        NetExt.ext0_lap (centred x L) (fun i => (1 : Site d → ℝ) i) y hy
      change HarmSq.lin e x y ^ 2 + 1 / (d : ℝ) * gpot (centred x L) 1 y = _
      rw [HarmSq.nbrAvg_add_mul, HarmSq.nbrAvg_sq he]
      linear_combination (1 / (d : ℝ)) * h1
  have h : HarmSq.lin e x x ^ 2 + 1 / (d : ℝ) * gpot (centred x L) 1 x
      = harm (centred x L) (fun y => HarmSq.lin e x y ^ 2) x :=
    congrFun ((h3a d (centred x L)).2.1 _ _ hext) x
  rw [HarmSq.lin_self] at h
  exact h.symm.trans (by ring)

end HeightStacks.Threshold
