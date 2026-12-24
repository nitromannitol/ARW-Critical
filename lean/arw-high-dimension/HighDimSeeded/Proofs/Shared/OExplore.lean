import HighDimSeeded.Cuts.TiltMix

/-!
# Explorations of forests with directions

Facts on `gExplore`, `oAdd` and the free rule `oFreeAdd`: what one step changes, when the two
rules agree, explorations along a concatenation of lists, and the weight of a set of directions.
-/

set_option autoImplicit false

open ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.OExplore

variable {d : ℕ}

/-- The unit steps in different directions are different. -/
lemma nbr_zero_injective : Function.Injective (nbr (0 : Site d)) := by
  intro p q h
  have h1 : p.1 = q.1 := by
    by_contra hne
    have h2 := congrFun h p.1
    simp only [nbr, Function.update_self, Function.update_of_ne hne] at h2
    cases hb : p.2 <;> rw [hb] at h2 <;> simp at h2
  have h2 := congrFun h p.1
  simp only [nbr, Function.update_self] at h2
  rw [← h1, Function.update_self] at h2
  refine Prod.ext h1 ?_
  cases hp : p.2 <;> cases hq : q.2 <;> rw [hp, hq] at h2 <;> simp at h2 ⊢

lemma oAdd_apply_ne (F : OForest d) (k : ℕ) (c : (Fin d × Bool) × Bool × Bool) {j : ℕ}
    (h : j ≠ k) : oAdd F k c j = F j := by
  unfold oAdd
  exact Function.update_of_ne h _ _

lemma oFreeAdd_apply_ne (F : OForest d) (k : ℕ) (c : (Fin d × Bool) × Bool × Bool) {j : ℕ}
    (h : j ≠ k) : oFreeAdd F k c j = F j := by
  unfold oFreeAdd
  exact Function.update_of_ne h _ _

/-- The two rules agree when no earlier vertex sits where the new one lands. -/
lemma oAdd_eq_oFreeAdd (F : OForest d) (k : ℕ) (c : (Fin d × Bool) × Bool × Bool)
    (h : ∀ j < k, (F j).isSome = true → opos F j ≠ opos F (parent k) + nbr (0 : Site d) c.1) :
    oAdd F k c = oFreeAdd F k c := by
  have e : (Finset.range k).filter (fun j => (F j).isSome = true ∧
      opos F j = opos F (parent k) + nbr (0 : Site d) c.1) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun j hj hc => ?_
    exact h j (Finset.mem_range.1 hj) hc.1 hc.2
  unfold oAdd oFreeAdd
  simp only [e, Finset.not_nonempty_empty, dite_false, decide_false, Bool.not_false]

lemma gExplore_append (add : OForest d → ℕ → (Fin d × Bool) × Bool × Bool → OForest d)
    (lam r : ℝ) (Φ : OForest d → ℝ) (ks' : List ℕ) :
    ∀ ks F, gExplore add lam r Φ (ks ++ ks') F
      = gExplore add lam r (gExplore add lam r Φ ks') ks F := by
  intro ks
  induction ks with
  | nil => intro F; rfl
  | cons k ks ih =>
      intro F
      simp only [List.cons_append, gExplore, ih]

/-- The weight of the choices whose direction lies in `D`. -/
lemma sum_oWeight_dir (hd : 1 ≤ d) (lam r : ℝ) (D : Finset (Fin d × Bool)) :
    ∑ c, (if c.1 ∈ D then oWeight d lam r c else 0) = D.card / (2 * d) := by
  have hd' : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    exact this.ne'
  have e : ∀ x : Fin d × Bool,
      (∑ y : Bool × Bool, if x ∈ D then oWeight d lam r (x, y) else 0)
        = if x ∈ D then 1 / (2 * d : ℝ) else 0 := by
    intro x
    split
    · simp only [oWeight, Fintype.sum_prod_type, Fintype.sum_bool, ite_true,
        Bool.false_eq_true, ite_false]
      ring
    · simp
  rw [Fintype.sum_prod_type]
  simp only [e]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  ring

end ArwHighDim.Seeded.OExplore
