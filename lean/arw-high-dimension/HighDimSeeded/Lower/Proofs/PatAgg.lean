/-
`PatAggStmt`: a sum over sets with coefficients constant on each pattern is a sum over placements,
and the kernel of the patterns is bounded by the kernel of the sets.
-/
import HighDimSeeded.Lower.Cuts.Pat

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

private lemma list_sum_finset_sum {ι κ : Type*} [Fintype κ] (l : List ι) (g : ι → κ → ℝ) :
    (l.map fun x => ∑ A, g x A).sum = ∑ A, (l.map fun x => g x A).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Finset.sum_add_distrib]

/-- A sum over placements is a sum over sets, each counted with the number of its placements. -/
private lemma sum_place (P : Pattern) (Q : Finset (Torus d n) → ℝ) :
    ∑ e : Place P d n, Q (P.img e)
      = ∑ A : Finset (Torus d n),
          ((Finset.univ.filter fun e : Place P d n => P.img e = A).card : ℝ) * Q A := by
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Place P d n)) (fun e => P.img e)]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.1 he).2]

/-- The sum over placements with weights `w` is the sum over sets with coefficients `c`. -/
private lemma sum_patterns (Ql : List (Pattern × ℕ)) (c Q : Finset (Torus d n) → ℝ)
    (w : Pattern → ℝ) (hw : ∀ x ∈ Ql, ∀ e : Place x.1 d n, c (x.1.img e) = w x.1)
    (hcov : ∀ A : Finset (Torus d n),
      (Ql.map fun x => ((Finset.univ.filter fun e : Place x.1 d n => x.1.img e = A).card : ℝ)
        / x.2).sum = 1 ∨ c A = 0) :
    (Ql.map fun x => w x.1 / x.2 * ∑ e : Place x.1 d n, Q (x.1.img e)).sum
      = ∑ A : Finset (Torus d n), c A * Q A := by
  have h1 : ∀ x ∈ Ql, w x.1 / x.2 * ∑ e : Place x.1 d n, Q (x.1.img e)
      = ∑ A : Finset (Torus d n), c A * Q A *
          (((Finset.univ.filter fun e : Place x.1 d n => x.1.img e = A).card : ℝ) / x.2) := by
    intro x hx
    rw [sum_place, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rcases (Finset.univ.filter fun e : Place x.1 d n => x.1.img e = A).eq_empty_or_nonempty
      with h | ⟨e, he⟩
    · rw [h]
      simp
    · rw [← (Finset.mem_filter.1 he).2, hw x hx e]
      ring
  rw [List.map_congr_left h1, list_sum_finset_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [List.sum_map_mul_left]
  rcases hcov A with h | h
  · rw [h, mul_one]
  · simp [h]

theorem PatAggStmt_holds : PatAggStmt := by
  intro d n Ql c v _ hc hcov
  refine ⟨fun Q => ?_, fun a b => ?_⟩
  · exact (sum_patterns Ql c Q v hc fun A => (hcov A).imp_right And.left).symm
  · have h := sum_patterns Ql (fun A => |c A|) (fun A => if a ∈ A ∧ b ∈ A then 1 else 0)
      (fun P => |v P|) (fun x hx e => by rw [hc x hx e])
      fun A => (hcov A).imp_right fun h => by rw [h.1, abs_zero]
    rw [Finset.sum_filter]
    refine le_of_eq (Eq.trans (congrArg List.sum (List.map_congr_left fun x _ => ?_))
      (h.trans (Finset.sum_congr rfl fun A _ => mul_boole _ _)))
    rw [Finset.sum_boole, abs_div, Nat.abs_cast]

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.PatAggStmt_holds
