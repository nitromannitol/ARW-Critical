module

public import DimRed.Later.Pieces

@[expose] public section

/-! The walk on the square lattice as two independent walks in the diagonal coordinates. -/

namespace DimRed.Later

open LatticeProb Finset

lemma pascal_sum (g : ℕ → ℝ) (t : ℕ) :
    ∑ a ∈ range (t + 1), (t.choose a : ℝ) * (g a + g (a + 1))
      = ∑ a ∈ range (t + 2), ((t + 1).choose a : ℝ) * g a := by
  rw [sum_choose_succ_mul (fun i _ => g i) t, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by rw [mul_add]

lemma pascal_sum_two (F : ℕ → ℕ → ℝ) (t : ℕ) :
    ∑ a ∈ range (t + 1), ∑ b ∈ range (t + 1), (t.choose a : ℝ) * (t.choose b : ℝ)
        * (F a b + F (a + 1) b + (F a (b + 1) + F (a + 1) (b + 1)))
      = ∑ a ∈ range (t + 2), ∑ b ∈ range (t + 2),
          ((t + 1).choose a : ℝ) * ((t + 1).choose b : ℝ) * F a b := by
  calc _ = ∑ a ∈ range (t + 1), (t.choose a : ℝ)
        * ∑ b ∈ range (t + 2), ((t + 1).choose b : ℝ) * (F a b + F (a + 1) b) := by
        refine sum_congr rfl fun a _ => ?_
        rw [← pascal_sum (fun b => F a b + F (a + 1) b), mul_sum]
        exact sum_congr rfl fun b _ => by ring
    _ = ∑ b ∈ range (t + 2), ((t + 1).choose b : ℝ)
        * ∑ a ∈ range (t + 1), (t.choose a : ℝ) * (F a b + F (a + 1) b) := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring
    _ = ∑ b ∈ range (t + 2), ((t + 1).choose b : ℝ)
        * ∑ a ∈ range (t + 2), ((t + 1).choose a : ℝ) * F a b :=
        sum_congr rfl fun b _ => by rw [pascal_sum (fun a => F a b)]
    _ = _ := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- The site reached after `t` steps with `a` and `b` upward moves of the diagonal walks. -/
def walkSite (t a b : ℕ) : Site 2 := ![(a : ℤ) + b - t, (a : ℤ) - b]

lemma walkSite_nbrs (t a b : ℕ) :
    walkSite t a b + unit 0 = walkSite (t + 1) (a + 1) (b + 1) ∧
      walkSite t a b - unit 0 = walkSite (t + 1) a b ∧
      walkSite t a b + unit 1 = walkSite (t + 1) (a + 1) b ∧
      walkSite t a b - unit 1 = walkSite (t + 1) a (b + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;> simp [walkSite, unit] <;> ring)

theorem planarWalk_holds : PlanarWalk := by
  intro f t
  change (walkStep^[t] f) 0 = ∑ a ∈ range (t + 1), ∑ b ∈ range (t + 1),
    (t.choose a : ℝ) * (t.choose b : ℝ) / 4 ^ t * f (walkSite t a b)
  induction t generalizing f with
  | zero =>
    have h : walkSite 0 0 0 = 0 := by
      ext i
      fin_cases i <;> simp [walkSite]
    simp [h]
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih (walkStep f)]
    have hstep : ∀ a b : ℕ, walkStep f (walkSite t a b)
        = (f (walkSite (t + 1) a b) + f (walkSite (t + 1) (a + 1) b)
            + (f (walkSite (t + 1) a (b + 1)) + f (walkSite (t + 1) (a + 1) (b + 1)))) / 4 := by
      intro a b
      obtain ⟨h1, h2, h3, h4⟩ := walkSite_nbrs t a b
      simp only [walkStep, nbrSumR, Fin.sum_univ_two, h1, h2, h3, h4]
      ring
    have h := pascal_sum_two (fun a b => f (walkSite (t + 1) a b)) t
    have hl : ∑ a ∈ range (t + 1), ∑ b ∈ range (t + 1),
          (t.choose a : ℝ) * (t.choose b : ℝ) / 4 ^ t * walkStep f (walkSite t a b)
        = (∑ a ∈ range (t + 1), ∑ b ∈ range (t + 1), (t.choose a : ℝ) * (t.choose b : ℝ)
            * (f (walkSite (t + 1) a b) + f (walkSite (t + 1) (a + 1) b)
              + (f (walkSite (t + 1) a (b + 1)) + f (walkSite (t + 1) (a + 1) (b + 1)))))
          / 4 ^ (t + 1) := by
      simp only [sum_div]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [hstep, pow_succ]
      field_simp
    rw [hl, h]
    simp only [sum_div]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

end DimRed.Later
