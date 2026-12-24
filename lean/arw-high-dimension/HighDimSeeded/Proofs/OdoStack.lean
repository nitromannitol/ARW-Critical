/-
Least action for the walk with retention: its number of jumps is the least total of a finite
solution of the equations of the numbers of jumps, and at such a solution the visited sites are
those at which something arrives.
-/
import HighDimSeeded.Proofs.Shared.Stacks

set_option autoImplicit false

open ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

variable {d : ℕ}

theorem OdoStackStmt_holds : OdoStackStmt := by
  intro _ d seed κ hinf
  have hinf' : ∀ x, {i | (seedEnv seed κ).1.2 x i ≠ none}.Infinite := by
    rw [seedEnv_stack]
    exact hinf
  have hjc : ∀ l, jumpCountK (seedEnv seed κ) l = (odoL κ l).sum fun _ n => n := by
    intro l
    rw [← odoL_seedEnv seed κ l, sum_odoL]
  have hupper : (JK nbr (α0 d) (seedEnv seed κ) : ℝ≥0∞) ≤ minJumps seed κ := by
    refine le_iInf₂ fun u hu => ?_
    have h1 : JK nbr (α0 d) (seedEnv seed κ) ≤ ((u.sum fun _ n => n : ℕ) : ℕ∞) := by
      refine iSup₂_le fun l hl => ?_
      rw [hjc]
      exact_mod_cast sum_mono (odoL_le_solution seed κ u hu l hl)
    have h2 := ENat.toENNReal_le.2 h1
    rw [ENat.toENNReal_coe] at h2
    exact h2
  -- when the number of jumps is finite, a stabilizing list attains it
  have hstab : JK nbr (α0 d) (seedEnv seed κ) ≠ ⊤ → ∃ l,
      LegalK nbr (α0 d) (seedEnv seed κ) l ∧ IsOdo seed κ (odoL κ l) := by
    intro htop
    obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 htop
    obtain ⟨l, hl, hs⟩ := exists_stable (seedEnv seed κ) hinf' N fun l hl => by
      have : (jumpCountK (seedEnv seed κ) l : ℕ∞) ≤ JK nbr (α0 d) (seedEnv seed κ) :=
        le_iSup₂ (f := fun l (_ : LegalK nbr (α0 d) (seedEnv seed κ) l) =>
          (jumpCountK (seedEnv seed κ) l : ℕ∞)) l hl
      rw [← hN] at this
      exact_mod_cast this
    exact ⟨l, hl, isOdo_of_stable seed κ hinf l hl hs⟩
  have hle : ∀ l, LegalK nbr (α0 d) (seedEnv seed κ) l →
      (((odoL κ l).sum fun _ n => n : ℕ) : ℝ≥0∞) ≤ JK nbr (α0 d) (seedEnv seed κ) := by
    intro l hl
    have h1 : (jumpCountK (seedEnv seed κ) l : ℕ∞) ≤ JK nbr (α0 d) (seedEnv seed κ) :=
      le_iSup₂ (f := fun l (_ : LegalK nbr (α0 d) (seedEnv seed κ) l) =>
        (jumpCountK (seedEnv seed κ) l : ℕ∞)) l hl
    rw [hjc] at h1
    have h2 := ENat.toENNReal_le.2 h1
    rw [ENat.toENNReal_coe] at h2
    exact h2
  have heq : (JK nbr (α0 d) (seedEnv seed κ) : ℝ≥0∞) = minJumps seed κ := by
    refine le_antisymm hupper ?_
    by_cases htop : JK nbr (α0 d) (seedEnv seed κ) = ⊤
    · rw [htop]
      exact le_top
    obtain ⟨l, hl, hodo⟩ := hstab htop
    exact (iInf₂_le _ hodo).trans (hle l hl)
  refine ⟨heq, fun u hu hmin x => ?_⟩
  have htop : JK nbr (α0 d) (seedEnv seed κ) ≠ ⊤ := by
    intro h
    rw [h, ← hmin] at heq
    exact ENNReal.natCast_ne_top _ heq.symm
  obtain ⟨l, hl, hodo⟩ := hstab htop
  have hlu : odoL κ l = u := by
    refine Finsupp.ext (eq_of_le_sum (odoL_le_solution seed κ u hu l hl) ?_)
    have h1 : minJumps seed κ ≤ (((odoL κ l).sum fun _ n => n : ℕ) : ℝ≥0∞) :=
      iInf₂_le (f := fun (u : Site d →₀ ℕ) (_ : IsOdo seed κ u) =>
        ((u.sum fun _ n => n : ℕ) : ℝ≥0∞)) _ hodo
    rw [← hmin] at h1
    exact_mod_cast h1
  constructor
  · rintro ⟨l', hl', ha⟩
    have h1 := inflow_pos_of_active (seedEnv seed κ) l' hl' x ha
    rw [odoL_seedEnv, inflow_seedEnv] at h1
    exact h1.trans_le (inflow_mono κ (odoL_le_solution seed κ u hu l' hl') x)
  · intro h
    refine visited_of_inflow (seedEnv seed κ) l hl x ?_
    rw [odoL_seedEnv, inflow_seedEnv, hlu]
    exact h

end ArwHighDim.Seeded
